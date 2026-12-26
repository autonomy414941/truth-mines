module

public import TruthMines.Results.MetricTSPOneTwoGap.OneEdgeGraphDecomposition
public import TruthMines.Results.MetricTSPOneTwoGap.CaterpillarPathCover

/-!
# Anchor-Aware Adaptive Path & Odd-Cycle Merging for the `11 / 9` Bound

Formalizes the potential functions `E_star` and `Phi_chain` built from the two-ended caterpillar
spine weight `pathWStar`, together with the primitive cost-`1` path-cover transitions
(`freeze_endpoint`, `op_merge_step`, `op_rotate_closed_pair`, `op_freeze_and_merge`,
`op_detach_and_bridge_two`, and `op_detach_and_bridge_three`) used by the two-phase adaptive
odd-cycle merging algorithm.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- `U` consists exclusively of endpoints (`head` or `getLast`) of paths in `pc.paths`. -/
def IsEndpointSet {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) (U : Finset (Fin N)) : Prop :=
  (∀ u ∈ U, ∃ P ∈ pc.paths, ∃ hP : P ≠ [], u = P.head hP ∨ u = P.getLast hP) ∧
  (∀ u ∈ U, ∀ P ∈ pc.paths, u ∈ P → ∃ hP : P ≠ [], u = P.head hP ∨ u = P.getLast hP)

lemma IsEndpointSet.mono {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    {pc : PathCover c S} {U U' : Finset (Fin N)}
    (h : IsEndpointSet pc U) (hsub : U' ⊆ U) : IsEndpointSet pc U' :=
  ⟨fun u hu => h.1 u (hsub hu), fun u hu => h.2 u (hsub hu)⟩

lemma PathCover.paths_nodup {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) : pc.paths.Nodup := by
  have helper : ∀ (L : List (List (Fin N))),
      L.Pairwise (fun P₁ P₂ => Disjoint P₁.toFinset P₂.toFinset) →
      (∀ P ∈ L, IsCostOnePath c P) → L.Nodup := by
    intro L hpw hall
    induction hpw with
    | nil => exact List.Pairwise.nil
    | @cons P ps hP_disj _ ih =>
      refine List.nodup_cons.mpr ⟨?_, ih (fun Q hQ => hall Q (List.mem_cons_of_mem P hQ))⟩
      intro hP_in
      have hPne : P ≠ [] := (hall P List.mem_cons_self).1
      have hv : P.head hPne ∈ P.toFinset := List.mem_toFinset.mpr (List.head_mem hPne)
      exact Finset.disjoint_left.mp (hP_disj P hP_in) hv hv
  exact helper pc.paths pc.pairwise_disj pc.all_costOne

lemma PathCover.unique_path_of_mem {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {u : Fin N} {P₁ P₂ : List (Fin N)}
    (h₁ : P₁ ∈ pc.paths) (h₂ : P₂ ∈ pc.paths) (hu₁ : u ∈ P₁) (hu₂ : u ∈ P₂) :
    P₁ = P₂ := by
  have hpw_forall :
      ∀ (L : List (List (Fin N))),
        L.Pairwise (fun A B => Disjoint A.toFinset B.toFinset) →
        ∀ (i j : Fin L.length), i ≠ j → Disjoint (L[i.1]'i.2).toFinset (L[j.1]'j.2).toFinset := by
    intro L
    induction L with
    | nil => intro _ i; exact Fin.elim0 i
    | cons X tl ih =>
      intro hpw ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases List.pairwise_cons.mp hpw with ⟨hX, htl⟩
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hj' : j' < tl.length := by simp at hj; omega
          exact hX (tl[j']'hj') (List.getElem_mem hj')
      | succ i' =>
        have hi' : i' < tl.length := by simp at hi; omega
        cases j with
        | zero => exact (hX (tl[i']'hi') (List.getElem_mem hi')).symm
        | succ j' =>
          have hj' : j' < tl.length := by simp at hj; omega
          have hne' : (⟨i', hi'⟩ : Fin tl.length) ≠ ⟨j', hj'⟩ := by
            intro h; apply hij; ext; simpa using congrArg Fin.val h
          exact ih htl ⟨i', hi'⟩ ⟨j', hj'⟩ hne'
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem h₂
  by_cases hij : (⟨i₁, hi₁⟩ : Fin pc.paths.length) = ⟨i₂, hi₂⟩
  · have hv : i₁ = i₂ := congrArg Fin.val hij
    subst hv; exact hEq₂
  · exfalso
    have hdisj := hpw_forall pc.paths pc.pairwise_disj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hij
    rw [hEq₂] at hdisj
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hu₁) (List.mem_toFinset.mpr hu₂)

/-- The opposite endpoint of `P` from `u` (equals `u` when `P = [u]`). -/
def otherEnd {N : ℕ} (P : List (Fin N)) (hP : P ≠ []) (u : Fin N) : Fin N :=
  if u = P.head hP then P.getLast hP else P.head hP

lemma head_ne_getLast_of_nodup_ge_two {N : ℕ} {P : List (Fin N)}
    (hP : P ≠ []) (hnd : P.Nodup) (h2 : 2 ≤ P.length) :
    P.head hP ≠ P.getLast hP := by
  rcases P with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · exact absurd rfl hP
  · simp at h2
  · intro hEq
    have hlast : (a :: b :: tl).getLast hP = (b :: tl).getLast (List.cons_ne_nil b tl) :=
      List.getLast_cons (List.cons_ne_nil b tl)
    have hmem : (b :: tl).getLast (List.cons_ne_nil b tl) ∈ b :: tl :=
      List.getLast_mem (List.cons_ne_nil b tl)
    have ha : a = (b :: tl).getLast (List.cons_ne_nil b tl) := by
      simpa [hlast] using hEq
    exact (List.nodup_cons.mp hnd).1 (ha ▸ hmem)

lemma otherEnd_invol {N : ℕ} {P : List (Fin N)} (hP : P ≠ []) (hnd : P.Nodup)
    {u : Fin N} (hu : u = P.head hP ∨ u = P.getLast hP) :
    (otherEnd P hP u = P.head hP ∨ otherEnd P hP u = P.getLast hP) ∧
    otherEnd P hP (otherEnd P hP u) = u ∧
    (otherEnd P hP u = u ↔ P.length = 1) := by
  dsimp [otherEnd]
  by_cases h1 : P.head hP = P.getLast hP
  · have hlen1 : P.length = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ P.length := by
        rcases P with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · exact absurd rfl hP
        · exact absurd rfl hne1
        · simp
      exact head_ne_getLast_of_nodup_ge_two hP hnd hge2 h1
    rcases hu with rfl | rfl
    · simp [← h1, hlen1]
    · simp [← h1, hlen1]
  · have hlen_ne1 : P.length ≠ 1 := by
      intro hl1
      rcases P with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · exact absurd rfl hP
      · exact h1 rfl
      · simp at hl1
    rcases hu with rfl | rfl
    · simp [Ne.symm h1, hlen_ne1]
    · simp [Ne.symm h1, h1, hlen_ne1]

/-- Partner endpoint of `u ∈ U` in `pc`. -/
noncomputable def partnerOf {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    (u : Fin N) (hu : u ∈ U) : Fin N :=
  let hex := hEnd.1 u hu
  let P := Classical.choose hex
  let hP : P ≠ [] := Classical.choose (Classical.choose_spec hex).2
  otherEnd P hP u

lemma partnerOf_spec {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u : Fin N} (hu : u ∈ U) {P : List (Fin N)} (hP_in : P ∈ pc.paths) (huP : u ∈ P) :
    ∃ hP : P ≠ [], (u = P.head hP ∨ u = P.getLast hP) ∧
      partnerOf pc hEnd u hu = otherEnd P hP u := by
  let hex := hEnd.1 u hu
  let P₀ := Classical.choose hex
  have hP₀_in : P₀ ∈ pc.paths := (Classical.choose_spec hex).1
  let hP₀ : P₀ ≠ [] := Classical.choose (Classical.choose_spec hex).2
  have hu₀ : u = P₀.head hP₀ ∨ u = P₀.getLast hP₀ :=
    Classical.choose_spec (Classical.choose_spec hex).2
  have hu_mem₀ : u ∈ P₀ := hu₀.elim (fun h => h ▸ List.head_mem hP₀) (fun h => h ▸ List.getLast_mem hP₀)
  have hEq : P = P₀ := pc.unique_path_of_mem hP_in hP₀_in huP hu_mem₀
  subst hEq
  exact ⟨hP₀, hu₀, rfl⟩

lemma partnerOf_mem_path {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u : Fin N} (hu : u ∈ U) {P : List (Fin N)} (hP_in : P ∈ pc.paths) (huP : u ∈ P) :
    partnerOf pc hEnd u hu ∈ P := by
  obtain ⟨hP, _, hEq⟩ := partnerOf_spec pc hEnd hu hP_in huP
  rw [hEq]
  dsimp [otherEnd]
  split_ifs
  · exact List.getLast_mem hP
  · exact List.head_mem hP

lemma partnerOf_ne_self {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U) {u : Fin N} (hu : u ∈ U) :
    partnerOf pc hEnd u hu ≠ u := by
  obtain ⟨P, hP_in, hP, hu_end⟩ := hEnd.1 u hu
  have huP : u ∈ P := hu_end.elim (fun h => h ▸ List.head_mem hP) (fun h => h ▸ List.getLast_mem hP)
  obtain ⟨hP', hu_end', hEq⟩ := partnerOf_spec pc hEnd hu hP_in huP
  rw [hEq]
  intro hself
  have h1 := ((otherEnd_invol hP' (pc.all_costOne P hP_in).2.1 hu_end').2.2).mp hself
  have h2 := hGe2 P hP_in
  omega

lemma partnerOf_symm {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (heq : partnerOf pc hEnd u hu = v) :
    partnerOf pc hEnd v hv = u := by
  obtain ⟨P, hP_in, hP, hu_end⟩ := hEnd.1 u hu
  have huP : u ∈ P := hu_end.elim (fun h => h ▸ List.head_mem hP) (fun h => h ▸ List.getLast_mem hP)
  obtain ⟨hP', _, hpu⟩ := partnerOf_spec pc hEnd hu hP_in huP
  have hvP : v ∈ P := heq ▸ partnerOf_mem_path pc hEnd hu hP_in huP
  obtain ⟨hP'', _, hpv⟩ := partnerOf_spec pc hEnd hv hP_in hvP
  have hnd : P.Nodup := (pc.all_costOne P hP_in).2.1
  rw [hpv, ← heq, hpu]
  exact (otherEnd_invol hP hnd hu_end).2.1

lemma erase_nodup_props {N : ℕ} :
    ∀ (L : List (List (Fin N))) (_hnd : L.Nodup)
      (_hpw : L.Pairwise (fun A B => Disjoint A.toFinset B.toFinset))
      {X : List (Fin N)} (_hX : X ∈ L),
      (L.erase X).Nodup ∧
      (L.erase X).length + 1 = L.length ∧
      (∀ Y, Y ∈ L.erase X ↔ Y ∈ L ∧ Y ≠ X) ∧
      (L.erase X).Pairwise (fun A B => Disjoint A.toFinset B.toFinset) ∧
      (∀ Y ∈ L.erase X, Disjoint X.toFinset Y.toFinset) ∧
      pathListUnion L = X.toFinset ∪ pathListUnion (L.erase X) ∧
      (∀ g : List (Fin N) → ℤ, (L.map g).sum = g X + ((L.erase X).map g).sum)
  | [], _, _, _, hX => by simp at hX
  | A :: tl, hnd, hpw, X, hX => by
    classical
    rcases List.nodup_cons.mp hnd with ⟨hA_not, hnd_tl⟩
    rcases List.pairwise_cons.mp hpw with ⟨hA_disj, hpw_tl⟩
    by_cases hXA : X = A
    · subst hXA
      simp only [List.erase_cons_head]
      refine ⟨hnd_tl, rfl, ?_, hpw_tl, hA_disj, rfl, fun g => by simp⟩
      intro Y
      refine ⟨fun hY => ⟨List.mem_cons_of_mem X hY, fun hEq => hA_not (hEq ▸ hY)⟩, ?_⟩
      rintro ⟨hY_cons, hY_ne⟩
      rcases List.mem_cons.mp hY_cons with rfl | hY_tl
      · exact absurd rfl hY_ne
      · exact hY_tl
    · have hAX : A ≠ X := fun h => hXA h.symm
      have hX_tl : X ∈ tl := by
        rcases List.mem_cons.mp hX with rfl | h1
        · exact absurd rfl hXA
        · exact h1
      obtain ⟨ih_nd, ih_len, ih_mem, ih_pw, ih_disj, ih_un, ih_sum⟩ :=
        erase_nodup_props tl hnd_tl hpw_tl hX_tl
      have hErase : (A :: tl).erase X = A :: tl.erase X :=
        List.erase_cons_tail (by simp [hAX])
      rw [hErase]
      refine ⟨List.nodup_cons.mpr ⟨fun h => hA_not ((ih_mem A).mp h).1, ih_nd⟩,
        by simp only [List.length_cons]; omega,
        ?_,
        List.pairwise_cons.mpr ⟨fun Y hY => hA_disj Y ((ih_mem Y).mp hY).1, ih_pw⟩,
        ?_,
        ?_,
        fun g => by simp only [List.map_cons, List.sum_cons, ih_sum g]; omega⟩
      · intro Y
        simp only [List.mem_cons, ih_mem Y]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hAX⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · intro Y hY
        rcases List.mem_cons.mp hY with rfl | hY_er
        · exact (hA_disj X hX_tl).symm
        · exact ih_disj Y hY_er
      · simp only [pathListUnion, ih_un]
        ext z; simp only [mem_union]; tauto

/-!
## Congruence & Append-Monotonicity Lemmas for `endPsi`, `pathWStar`, and `Phi_chain`
-/

lemma endPsi_of_head_notMem_U {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (hP : P ≠ []) (hu : P.head hP ∉ U) :
    endPsi A_pts U P = endPsi A_pts ∅ P := by
  rcases P with _ | ⟨u, _ | ⟨n1, rest⟩⟩
  · exact absurd rfl hP
  · change u ∉ U at hu; simp [endPsi, hu]
  · change u ∉ U at hu; simp [endPsi, hu]

lemma endPsi_congr_head {N : ℕ} (A_pts U₁ U₂ : Finset (Fin N)) {P : List (Fin N)}
    (hP : P ≠ []) (hEq : P.head hP ∈ U₁ ↔ P.head hP ∈ U₂) :
    endPsi A_pts U₁ P = endPsi A_pts U₂ P := by
  by_cases h1 : P.head hP ∈ U₁
  · rw [endPsi_of_head_mem_U A_pts U₁ hP h1, endPsi_of_head_mem_U A_pts U₂ hP (hEq.mp h1)]
  · rw [endPsi_of_head_notMem_U A_pts U₁ hP h1,
      endPsi_of_head_notMem_U A_pts U₂ hP (fun h2 => h1 (hEq.mpr h2))]

lemma pathWStar_congr_ends {N : ℕ} (A_pts U₁ U₂ : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ [])
    (hL : P.head hP ∈ U₁ ↔ P.head hP ∈ U₂)
    (hR : P.getLast hP ∈ U₁ ↔ P.getLast hP ∈ U₂) :
    pathWStar A_pts U₁ P = pathWStar A_pts U₂ P := by
  classical
  have hPr : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
  have hR' : P.reverse.head hPr ∈ U₁ ↔ P.reverse.head hPr ∈ U₂ := by
    rwa [List.head_reverse hPr]
  have he1 : endPsi A_pts U₁ P = endPsi A_pts U₂ P := endPsi_congr_head A_pts U₁ U₂ hP hL
  have he2 : endPsi A_pts U₁ P.reverse = endPsi A_pts U₂ P.reverse :=
    endPsi_congr_head A_pts U₁ U₂ hPr hR'
  unfold pathWStar
  simp only [h2, ↓reduceDIte, he1, he2]
  have hc1 : (P.head hP ∉ U₁ ∧ P.getLast hP ∉ U₁ ∧ (P.head hP ∈ A_pts ∨ P.getLast hP ∈ A_pts)) ↔
      (P.head hP ∉ U₂ ∧ P.getLast hP ∉ U₂ ∧ (P.head hP ∈ A_pts ∨ P.getLast hP ∈ A_pts)) := by
    tauto
  have hc2 : (P.length = 2 ∧ P.head hP ∉ U₁ ∧ P.getLast hP ∉ U₁ ∧
        P.head hP ∉ A_pts ∧ P.getLast hP ∉ A_pts) ↔
      (P.length = 2 ∧ P.head hP ∉ U₂ ∧ P.getLast hP ∉ U₂ ∧
        P.head hP ∉ A_pts ∧ P.getLast hP ∉ A_pts) := by
    tauto
  simp only [hc1, hc2]

lemma pathWStar_of_head_mem_last_notMem {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ []) (hu : P.head hP ∈ U) (hv : P.getLast hP ∉ U) :
    pathWStar A_pts U P = endPsi A_pts ∅ P.reverse := by
  rw [pathWStar_of_head_mem_U A_pts U h2 hP hu]
  have hPr : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
  have hhr : P.reverse.head hPr ∉ U := by rwa [List.head_reverse hPr]
  exact endPsi_of_head_notMem_U A_pts U hPr hhr

lemma pathWStar_of_head_notMem_last_mem {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ []) (hu : P.head hP ∉ U) (hv : P.getLast hP ∈ U) :
    pathWStar A_pts U P = endPsi A_pts ∅ P := by
  rw [← pathWStar_reverse A_pts U P]
  have h2r : 2 ≤ P.reverse.length := by simpa using h2
  have hPr : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
  have hhr : P.reverse.head hPr ∈ U := by rwa [List.head_reverse hPr]
  have hlr : P.reverse.getLast hPr ∉ U := by rwa [List.getLast_reverse hPr]
  rw [pathWStar_of_head_mem_last_notMem A_pts U h2r hPr hhr hlr, List.reverse_reverse]

lemma endPsi_empty_append_le {N : ℕ} (A_pts : Finset (Fin N))
    {X : List (Fin N)} (hX : 2 ≤ X.length) (Y : List (Fin N)) :
    endPsi A_pts ∅ (X ++ Y) ≤ endPsi A_pts ∅ X := by
  rcases X with _ | ⟨u, _ | ⟨n1, rest⟩⟩
  · simp only [List.length_nil] at hX; omega
  · simp only [List.length_cons, List.length_nil] at hX; omega
  · simp only [List.cons_append]
    dsimp [endPsi]
    split_ifs with hu hn1
    · omega
    · omega
    · rcases rest with _ | ⟨n2, _ | ⟨n3, tl⟩⟩
      · rcases Y with _ | ⟨a, _ | ⟨b, ytl⟩⟩ <;> simp only [List.nil_append]
        · omega
        · omega
        · split_ifs <;> omega
      · rcases Y with _ | ⟨a, ytl⟩ <;> simp only [List.cons_append, List.nil_append]
        · omega
        · split_ifs <;> omega
      · rfl

lemma pathWStar_append_le_strong {N : ℕ} (A_pts U : Finset (Fin N))
    {X Y : List (Fin N)} (hX2 : 2 ≤ X.length) (hY2 : 2 ≤ Y.length)
    (hX : X ≠ []) (hY : Y ≠ []) :
    pathWStar A_pts U (X ++ Y) ≤
      (if X.head hX ∈ U then 0 else endPsi A_pts ∅ (X ++ Y)) +
      (if Y.getLast hY ∈ U then 0 else endPsi A_pts ∅ (Y.reverse ++ X.reverse)) := by
  classical
  have hXY2 : 2 ≤ (X ++ Y).length := by rw [List.length_append]; omega
  have hXY_ne2 : (X ++ Y).length ≠ 2 := by rw [List.length_append]; omega
  have hXY : X ++ Y ≠ [] := List.append_ne_nil_of_left_ne_nil hX Y
  have hhd : (X ++ Y).head hXY = X.head hX := head_append_left X Y hX
  have hlt : (X ++ Y).getLast hXY = Y.getLast hY := getLast_append_right X Y hY
  by_cases hxU : X.head hX ∈ U <;> by_cases hyU : Y.getLast hY ∈ U
  · rw [pathWStar_of_both_mem_U A_pts U hXY2 hXY (hhd ▸ hxU) (hlt ▸ hyU)]
    simp [hxU, hyU]
  · rw [pathWStar_of_head_mem_last_notMem A_pts U hXY2 hXY (hhd ▸ hxU) (hlt ▸ hyU), List.reverse_append]
    simp [hxU, hyU]
  · rw [pathWStar_of_head_notMem_last_mem A_pts U hXY2 hXY (hhd ▸ hxU) (hlt ▸ hyU)]
    simp [hxU, hyU]
  · simp only [hxU, hyU, ↓reduceIte]
    by_cases hA : X.head hX ∈ A_pts ∨ Y.getLast hY ∈ A_pts
    · rw [pathWStar_eq_neg_six A_pts U hXY2 hXY (hhd ▸ hxU) (hlt ▸ hyU)
        (by rwa [hhd, hlt])]
      have h1 := neg_three_le_endPsi A_pts ∅ (X ++ Y)
      have h2 := neg_three_le_endPsi A_pts ∅ (Y.reverse ++ X.reverse)
      omega
    · rw [pathWStar_eq_add_endPsi A_pts U hXY2 hXY
          (by rw [hhd, hlt]; exact fun h => hA h.2.2)
          (fun h => hXY_ne2 h.1),
        endPsi_of_head_notMem_U A_pts U hXY (hhd ▸ hxU)]
      have hXYr : (X ++ Y).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hXY
      have hhr : (X ++ Y).reverse.head hXYr ∉ U := by
        rw [List.head_reverse hXYr, hlt]; exact hyU
      rw [endPsi_of_head_notMem_U A_pts U hXYr hhr, List.reverse_append]

/-- Indicator (`1` or `0`) for a length-`2` path with both endpoints in `U`. -/
noncomputable def shortActInd {N : ℕ} (U : Finset (Fin N)) (P : List (Fin N)) : ℤ :=
  open Classical in
  if P.length = 2 ∧ (∀ h : P ≠ [], P.head h ∈ U ∧ P.getLast h ∈ U) then 1 else 0

/-- Indicator (`1` or `0`) for a length-`≥ 5` path with both endpoints in `U`. -/
noncomputable def long5ActInd {N : ℕ} (U : Finset (Fin N)) (P : List (Fin N)) : ℤ :=
  open Classical in
  if 5 ≤ P.length ∧ (∀ h : P ≠ [], P.head h ∈ U ∧ P.getLast h ∈ U) then 1 else 0

/-- Per-path potential weight in `Phi_chain`. -/
noncomputable def pathPhiWeight {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) : ℤ :=
  pathWStar A_pts U P - shortActInd U P + long5ActInd U P

/-- Main potential `E*_U(pc) = 9|pc| + ∑_{P ∈ pc} W*_U(P) - 3|U|`. -/
noncomputable def E_star {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (U : Finset (Fin N)) : ℤ :=
  9 * (pc.paths.length : ℤ) + (pc.paths.map (pathWStar A_pts U)).sum - 3 * (U.card : ℤ)

/-- Phase-1 open-chain potential `Φ_chain(pc, U) = E*_U(pc) - shortAct(pc, U) + long5Act(pc, U)`. -/
noncomputable def Phi_chain {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (U : Finset (Fin N)) : ℤ :=
  9 * (pc.paths.length : ℤ) + (pc.paths.map (pathPhiWeight A_pts U)).sum - 3 * (U.card : ℤ)

/-- Predicate for a half-frozen length-`2` path whose frozen endpoint lies outside `A_pts`. -/
def IsBadHalfShort {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) : Prop :=
  P.length = 2 ∧ ∃ hP : P ≠ [],
    (P.head hP ∈ U ∧ P.getLast hP ∉ U ∧ P.getLast hP ∉ A_pts) ∨
    (P.getLast hP ∈ U ∧ P.head hP ∉ U ∧ P.head hP ∉ A_pts)

lemma shortActInd_bounds {N : ℕ} (U : Finset (Fin N)) (P : List (Fin N)) :
    0 ≤ shortActInd U P ∧ shortActInd U P ≤ 1 := by
  classical
  unfold shortActInd
  split_ifs <;> omega

lemma long5ActInd_bounds {N : ℕ} (U : Finset (Fin N)) (P : List (Fin N)) :
    0 ≤ long5ActInd U P ∧ long5ActInd U P ≤ 1 := by
  classical
  unfold long5ActInd
  split_ifs <;> omega

lemma shortActInd_reverse {N : ℕ} (U : Finset (Fin N)) (P : List (Fin N)) :
    shortActInd U P.reverse = shortActInd U P := by
  classical
  unfold shortActInd
  by_cases hP : P = []
  · subst P; simp
  · have hPr : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
    have hc : (P.reverse.length = 2 ∧ ∀ h : P.reverse ≠ [], P.reverse.head h ∈ U ∧ P.reverse.getLast h ∈ U) ↔
        (P.length = 2 ∧ ∀ h : P ≠ [], P.head h ∈ U ∧ P.getLast h ∈ U) := by
      simp only [List.length_reverse]
      constructor
      · rintro ⟨hlen, hall⟩
        exact ⟨hlen, fun _ => ⟨by simpa using (hall hPr).2, by simpa using (hall hPr).1⟩⟩
      · rintro ⟨hlen, hall⟩
        exact ⟨hlen, fun _ => ⟨by simpa using (hall hP).2, by simpa using (hall hP).1⟩⟩
    simp only [hc]

lemma long5ActInd_reverse {N : ℕ} (U : Finset (Fin N)) (P : List (Fin N)) :
    long5ActInd U P.reverse = long5ActInd U P := by
  classical
  unfold long5ActInd
  by_cases hP : P = []
  · subst P; simp
  · have hPr : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
    have hc : (5 ≤ P.reverse.length ∧ ∀ h : P.reverse ≠ [], P.reverse.head h ∈ U ∧ P.reverse.getLast h ∈ U) ↔
        (5 ≤ P.length ∧ ∀ h : P ≠ [], P.head h ∈ U ∧ P.getLast h ∈ U) := by
      simp only [List.length_reverse]
      constructor
      · rintro ⟨hlen, hall⟩
        exact ⟨hlen, fun _ => ⟨by simpa using (hall hPr).2, by simpa using (hall hPr).1⟩⟩
      · rintro ⟨hlen, hall⟩
        exact ⟨hlen, fun _ => ⟨by simpa using (hall hP).2, by simpa using (hall hP).1⟩⟩
    simp only [hc]

lemma pathPhiWeight_reverse {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) :
    pathPhiWeight A_pts U P.reverse = pathPhiWeight A_pts U P := by
  dsimp [pathPhiWeight]
  rw [pathWStar_reverse, shortActInd_reverse, long5ActInd_reverse]

lemma untouched_path_invariants {N : ℕ} (A_pts U₁ U₂ : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ [])
    (hL : P.head hP ∈ U₁ ↔ P.head hP ∈ U₂)
    (hR : P.getLast hP ∈ U₁ ↔ P.getLast hP ∈ U₂) :
    pathWStar A_pts U₁ P = pathWStar A_pts U₂ P ∧
    shortActInd U₁ P = shortActInd U₂ P ∧
    long5ActInd U₁ P = long5ActInd U₂ P ∧
    pathPhiWeight A_pts U₁ P = pathPhiWeight A_pts U₂ P ∧
    (IsBadHalfShort A_pts U₁ P ↔ IsBadHalfShort A_pts U₂ P) := by
  classical
  have hw := pathWStar_congr_ends A_pts U₁ U₂ h2 hP hL hR
  have hends : (∀ h : P ≠ [], P.head h ∈ U₁ ∧ P.getLast h ∈ U₁) ↔
      (∀ h : P ≠ [], P.head h ∈ U₂ ∧ P.getLast h ∈ U₂) :=
    ⟨fun hall _ => ⟨hL.mp (hall hP).1, hR.mp (hall hP).2⟩,
     fun hall _ => ⟨hL.mpr (hall hP).1, hR.mpr (hall hP).2⟩⟩
  have hs : shortActInd U₁ P = shortActInd U₂ P := by
    unfold shortActInd; simp only [hends]
  have hl : long5ActInd U₁ P = long5ActInd U₂ P := by
    unfold long5ActInd; simp only [hends]
  refine ⟨hw, hs, hl, by dsimp [pathPhiWeight]; rw [hw, hs, hl], ?_⟩
  dsimp [IsBadHalfShort]
  constructor
  · rintro ⟨hlen, _, h1 | h2⟩
    · exact ⟨hlen, hP, Or.inl ⟨hL.mp h1.1, fun h => h1.2.1 (hR.mpr h), h1.2.2⟩⟩
    · exact ⟨hlen, hP, Or.inr ⟨hR.mp h2.1, fun h => h2.2.1 (hL.mpr h), h2.2.2⟩⟩
  · rintro ⟨hlen, _, h1 | h2⟩
    · exact ⟨hlen, hP, Or.inl ⟨hL.mpr h1.1, fun h => h1.2.1 (hR.mp h), h1.2.2⟩⟩
    · exact ⟨hlen, hP, Or.inr ⟨hR.mpr h2.1, fun h => h2.2.1 (hL.mp h), h2.2.2⟩⟩

lemma E_star_le_Phi_chain_of_no_shortAct {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (U : Finset (Fin N))
    (hNoShort : ∀ P ∈ pc.paths, ∀ hP : P ≠ [],
      ¬(P.length = 2 ∧ P.head hP ∈ U ∧ P.getLast hP ∈ U)) :
    E_star A_pts pc U ≤ Phi_chain A_pts pc U := by
  dsimp [E_star, Phi_chain]
  have hle : (pc.paths.map (pathWStar A_pts U)).sum ≤
      (pc.paths.map (pathPhiWeight A_pts U)).sum := by
    have helper : ∀ L : List (List (Fin N)),
        (∀ P ∈ L, ∀ hP : P ≠ [], ¬(P.length = 2 ∧ P.head hP ∈ U ∧ P.getLast hP ∈ U)) →
        (L.map (pathWStar A_pts U)).sum ≤ (L.map (pathPhiWeight A_pts U)).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons P tl ih =>
        intro hNo
        simp only [List.map_cons, List.sum_cons]
        have hs0 : shortActInd U P = 0 := by
          classical
          unfold shortActInd
          by_cases hP : P = []
          · subst P; simp
          · refine ite_eq_right_iff.mpr fun ⟨hlen, hall⟩ => ?_
            exact absurd ⟨hlen, (hall hP).1, (hall hP).2⟩ (hNo P List.mem_cons_self hP)
        have hl0 : 0 ≤ long5ActInd U P := (long5ActInd_bounds U P).1
        have htl := ih (fun Q hQ => hNo Q (List.mem_cons_of_mem P hQ))
        dsimp [pathPhiWeight]
        omega
    exact helper pc.paths hNoShort
  omega

/-- Oriented copy of the unique path in `pc.paths` containing `u ∈ U`, starting at `u`. -/
noncomputable def pathFrom {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    (u : Fin N) (hu : u ∈ U) : List (Fin N) :=
  open Classical in
  let hex := hEnd.1 u hu
  let P := Classical.choose hex
  let hP : P ≠ [] := Classical.choose (Classical.choose_spec hex).2
  if u = P.head hP then P else P.reverse

lemma pathFrom_spec {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u : Fin N} (hu : u ∈ U) {P : List (Fin N)} (hP_in : P ∈ pc.paths) (huP : u ∈ P) :
    let L := pathFrom pc hEnd u hu
    (L = P ∨ L = P.reverse) ∧
    IsCostOnePath c L ∧
    L.toFinset = P.toFinset ∧
    L.length = P.length ∧
    (∀ hL : L ≠ [], L.head hL = u ∧ L.getLast hL = partnerOf pc hEnd u hu) := by
  classical
  let hex := hEnd.1 u hu
  let P₀ := Classical.choose hex
  have hP₀_in : P₀ ∈ pc.paths := (Classical.choose_spec hex).1
  let hP₀ : P₀ ≠ [] := Classical.choose (Classical.choose_spec hex).2
  have hu₀ : u = P₀.head hP₀ ∨ u = P₀.getLast hP₀ :=
    Classical.choose_spec (Classical.choose_spec hex).2
  have hu_mem₀ : u ∈ P₀ := hu₀.elim (fun h => h ▸ List.head_mem hP₀) (fun h => h ▸ List.getLast_mem hP₀)
  have hEq : P₀ = P := pc.unique_path_of_mem hP₀_in hP_in hu_mem₀ huP
  have hCostP : IsCostOnePath c P := pc.all_costOne P hP_in
  have hPartEq : partnerOf pc hEnd u hu = otherEnd P₀ hP₀ u := rfl
  change (let L := if u = P₀.head hP₀ then P₀ else P₀.reverse;
    (L = P ∨ L = P.reverse) ∧ IsCostOnePath c L ∧ L.toFinset = P.toFinset ∧
      L.length = P.length ∧
      ∀ hL : L ≠ [], L.head hL = u ∧ L.getLast hL = partnerOf pc hEnd u hu)
  by_cases hhd : u = P₀.head hP₀
  · have hite : (if u = P₀.head hP₀ then P₀ else P₀.reverse) = P₀ := ite_eq_left_iff.mpr fun h => absurd hhd h
    dsimp only
    rw [hite]
    refine ⟨Or.inl hEq, hEq ▸ hCostP, by rw [hEq], by rw [hEq], fun hL => ⟨hhd.symm, ?_⟩⟩
    rw [hPartEq]; dsimp [otherEnd]; simp [hhd]
  · have hite : (if u = P₀.head hP₀ then P₀ else P₀.reverse) = P₀.reverse :=
      ite_eq_right_iff.mpr fun h => absurd h hhd
    have hlast : u = P₀.getLast hP₀ := hu₀.elim (fun h => absurd h hhd) id
    dsimp only
    rw [hite]
    refine ⟨Or.inr (by rw [hEq]), (hEq ▸ hCostP).reverse, by rw [List.toFinset_reverse, hEq],
      by rw [List.length_reverse, hEq], fun hL => ⟨?_, ?_⟩⟩
    · rw [List.head_reverse hL]; exact hlast.symm
    · rw [List.getLast_reverse hL, hPartEq]; dsimp [otherEnd]; simp [hhd]

lemma pathFrom_partner_eq_reverse {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (huv : partnerOf pc hEnd u hu = v) :
    pathFrom pc hEnd v hv = (pathFrom pc hEnd u hu).reverse := by
  classical
  obtain ⟨P, hP_in, hP_ne, hu_end⟩ := hEnd.1 u hu
  have huP : u ∈ P := hu_end.elim (fun h => h ▸ List.head_mem hP_ne) (fun h => h ▸ List.getLast_mem hP_ne)
  have hvP : v ∈ P := huv ▸ partnerOf_mem_path pc hEnd hu hP_in huP
  have hvu : partnerOf pc hEnd v hv = u := partnerOf_symm pc hEnd hu hv huv
  have hne_uv : u ≠ v := huv ▸ (partnerOf_ne_self pc hGe2 hEnd hu).symm
  obtain ⟨hLu_or, hLu_cost, _, _, hLu_ends⟩ := pathFrom_spec pc hEnd hu hP_in huP
  obtain ⟨hLv_or, hLv_cost, _, _, hLv_ends⟩ := pathFrom_spec pc hEnd hv hP_in hvP
  have hu_hd : (pathFrom pc hEnd u hu).head hLu_cost.1 = u := (hLu_ends hLu_cost.1).1
  have hv_hd : (pathFrom pc hEnd v hv).head hLv_cost.1 = v := (hLv_ends hLv_cost.1).1
  rcases hLu_or with hLu | hLu <;> rcases hLv_or with hLv | hLv
  · exfalso
    have : u = v := hu_hd.symm.trans ((by simp [hLu, hLv] : (pathFrom pc hEnd u hu).head hLu_cost.1 = (pathFrom pc hEnd v hv).head hLv_cost.1).trans hv_hd)
    exact hne_uv this
  · rw [hLu, hLv]
  · rw [hLu, hLv, List.reverse_reverse]
  · exfalso
    have : u = v := hu_hd.symm.trans ((by simp [hLu, hLv] : (pathFrom pc hEnd u hu).head hLu_cost.1 = (pathFrom pc hEnd v hv).head hLv_cost.1).trans hv_hd)
    exact hne_uv this

/-- Endpoint `u ∈ U` is safe to freeze (`Δ E_star ≤ +3` and never creates `IsBadHalfShort`). -/
def goodToFreeze {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) {U : Finset (Fin N)}
    (hEnd : IsEndpointSet pc U) (u : Fin N) (hu : u ∈ U) : Prop :=
  let L := pathFrom pc hEnd u hu
  let p := partnerOf pc hEnd u hu
  u ∈ A_pts ∨ (p ∉ U ∧ p ∈ A_pts) ∨
    (3 ≤ L.length ∧ match L with
      | _ :: n1 :: _ => n1 ∉ A_pts
      | _ => False)

lemma not_goodToFreeze_ge_three_iff {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) {U : Finset (Fin N)}
    (hEnd : IsEndpointSet pc U) {u : Fin N} (hu : u ∈ U)
    (h3 : 3 ≤ (pathFrom pc hEnd u hu).length) :
    ¬goodToFreeze A_pts pc hEnd u hu →
      u ∉ A_pts ∧
      ∃ (n1 : Fin N) (tl : List (Fin N)),
        pathFrom pc hEnd u hu = u :: n1 :: tl ∧ n1 ∈ A_pts ∧ 2 ≤ (n1 :: tl).length := by
  intro hng
  dsimp [goodToFreeze] at hng
  push Not at hng
  rcases hng with ⟨huA, _, hmatch⟩
  obtain ⟨P, hP_in, hP_ne, hu_end⟩ := hEnd.1 u hu
  have huP : u ∈ P := hu_end.elim (fun h => h ▸ List.head_mem hP_ne) (fun h => h ▸ List.getLast_mem hP_ne)
  obtain ⟨_, hL_cost, _, _, hL_ends⟩ := pathFrom_spec pc hEnd hu hP_in huP
  set L := pathFrom pc hEnd u hu
  rcases hL_eq : L with _ | ⟨x, _ | ⟨n1, tl⟩⟩
  · rw [hL_eq] at h3; simp at h3
  · rw [hL_eq] at h3; simp at h3
  · have hx : x = u := by
      have := (hL_ends hL_cost.1).1
      simpa [hL_eq] using this
    subst x
    have hn1_not_not : ¬(n1 ∉ A_pts) := by
      have := hmatch h3
      simpa [hL_eq] using this
    have hn1A : n1 ∈ A_pts := by
      by_contra hnot; exact hn1_not_not hnot
    have htl_ne : tl ≠ [] := by
      rw [hL_eq] at h3; intro h0; simp [h0] at h3
    exact ⟨huA, n1, tl, rfl, hn1A, by cases tl with | nil => exact absurd rfl htl_ne | cons _ _ => simp⟩

/-!
## Primitive 1: `freeze_endpoint` and `freeze_closed_pair`
-/

private lemma head_getLast_of_eq {N : ℕ} {A B : List (Fin N)}
    (hA : A ≠ []) (hB : B ≠ []) (h : A = B) :
    A.head hA = B.head hB ∧ A.getLast hA = B.getLast hB := by
  subst h; exact ⟨rfl, rfl⟩

theorem freeze_endpoint {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U) {u : Fin N} (hu : u ∈ U) :
    IsEndpointSet pc (U.erase u) ∧
    E_star A_pts pc (U.erase u) ≤ E_star A_pts pc U + 6 ∧
    Phi_chain A_pts pc (U.erase u) ≤ Phi_chain A_pts pc U + 7 ∧
    (u ∈ A_pts → E_star A_pts pc (U.erase u) ≤ E_star A_pts pc U) ∧
    (goodToFreeze A_pts pc hEnd u hu →
      E_star A_pts pc (U.erase u) ≤ E_star A_pts pc U + 3 ∧
      ∀ P ∈ pc.paths, IsBadHalfShort A_pts (U.erase u) P → IsBadHalfShort A_pts U P) ∧
    (∀ P ∈ pc.paths, IsBadHalfShort A_pts (U.erase u) P →
      IsBadHalfShort A_pts U P ∨
        (u ∈ P ∧ partnerOf pc hEnd u hu ∈ P ∧ partnerOf pc hEnd u hu ∈ U.erase u)) := by
  have hEnd' : IsEndpointSet pc (U.erase u) := hEnd.mono (erase_subset u U)
  obtain ⟨Pu, hPu_in, hPu_ne, hu_end⟩ := hEnd.1 u hu
  have huPu : u ∈ Pu := hu_end.elim (fun h => h ▸ List.head_mem hPu_ne) (fun h => h ▸ List.getLast_mem hPu_ne)
  obtain ⟨hLu_or, hLu_cost, hLu_fs, hLu_len, hLu_ends⟩ := pathFrom_spec pc hEnd hu hPu_in huPu
  let L := pathFrom pc hEnd u hu
  let p := partnerOf pc hEnd u hu
  have hL2 : 2 ≤ L.length := hLu_len ▸ hGe2 Pu hPu_in
  have hL_ne : L ≠ [] := hLu_cost.1
  have hL_hd : L.head hL_ne = u := (hLu_ends hL_ne).1
  have hL_lt : L.getLast hL_ne = p := (hLu_ends hL_ne).2
  have hp_ne_u : p ≠ u := partnerOf_ne_self pc hGe2 hEnd hu
  obtain ⟨_, _, h1_mem, _, h1_disj, _, h1_sum⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hPu_in
  let rest := pc.paths.erase Pu
  have hRestInv : ∀ R ∈ rest,
      pathWStar A_pts (U.erase u) R = pathWStar A_pts U R ∧
      pathPhiWeight A_pts (U.erase u) R = pathPhiWeight A_pts U R ∧
      (IsBadHalfShort A_pts (U.erase u) R ↔ IsBadHalfShort A_pts U R) := by
    intro R hR
    have hR_in : R ∈ pc.paths := ((h1_mem R).mp hR).1
    have hR_ne : R ≠ [] := (pc.all_costOne R hR_in).1
    have hR2 : 2 ≤ R.length := hGe2 R hR_in
    have hu_not_R : u ∉ R := fun huR =>
      Finset.disjoint_left.mp (h1_disj R hR) (List.mem_toFinset.mpr huPu) (List.mem_toFinset.mpr huR)
    have hhd_iff : R.head hR_ne ∈ U.erase u ↔ R.head hR_ne ∈ U :=
      mem_erase.trans (and_iff_right (fun hEq => hu_not_R (hEq ▸ List.head_mem hR_ne)))
    have hlt_iff : R.getLast hR_ne ∈ U.erase u ↔ R.getLast hR_ne ∈ U :=
      mem_erase.trans (and_iff_right (fun hEq => hu_not_R (hEq ▸ List.getLast_mem hR_ne)))
    obtain ⟨hw, _, _, hphi, hbad⟩ := untouched_path_invariants A_pts (U.erase u) U hR2 hR_ne hhd_iff hlt_iff
    exact ⟨hw, hphi, hbad⟩
  have hSumW_rest :
      (rest.map (pathWStar A_pts (U.erase u))).sum = (rest.map (pathWStar A_pts U)).sum := by
    rw [List.map_congr_left (fun R hR => (hRestInv R hR).1)]
  have hSumPhi_rest :
      (rest.map (pathPhiWeight A_pts (U.erase u))).sum = (rest.map (pathPhiWeight A_pts U)).sum := by
    rw [List.map_congr_left (fun R hR => (hRestInv R hR).2.1)]
  have hCardU : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
  have hW_Pu_eq_L : ∀ U', pathWStar A_pts U' Pu = pathWStar A_pts U' L := by
    intro U'; dsimp only [L]
    rcases hLu_or with hEq | hEq
    · rw [hEq]
    · rw [hEq, pathWStar_reverse]
  have hPhi_Pu_eq_L : ∀ U', pathPhiWeight A_pts U' Pu = pathPhiWeight A_pts U' L := by
    intro U'; dsimp only [L]
    rcases hLu_or with hEq | hEq
    · rw [hEq]
    · rw [hEq, pathPhiWeight_reverse]
  have hDeltaE :
      E_star A_pts pc (U.erase u) - E_star A_pts pc U =
        pathWStar A_pts (U.erase u) L - pathWStar A_pts U L + 3 := by
    dsimp [E_star]
    rw [h1_sum (pathWStar A_pts (U.erase u)), h1_sum (pathWStar A_pts U)]
    change (9 * (pc.paths.length : ℤ) +
        (pathWStar A_pts (U.erase u) Pu + (rest.map (pathWStar A_pts (U.erase u))).sum) -
        3 * ((U.erase u).card : ℤ)) -
      (9 * (pc.paths.length : ℤ) +
        (pathWStar A_pts U Pu + (rest.map (pathWStar A_pts U)).sum) - 3 * (U.card : ℤ)) = _
    rw [hSumW_rest, hW_Pu_eq_L (U.erase u), hW_Pu_eq_L U]
    omega
  have hDeltaPhi :
      Phi_chain A_pts pc (U.erase u) - Phi_chain A_pts pc U =
        pathPhiWeight A_pts (U.erase u) L - pathPhiWeight A_pts U L + 3 := by
    dsimp [Phi_chain]
    rw [h1_sum (pathPhiWeight A_pts (U.erase u)), h1_sum (pathPhiWeight A_pts U)]
    change (9 * (pc.paths.length : ℤ) +
        (pathPhiWeight A_pts (U.erase u) Pu + (rest.map (pathPhiWeight A_pts (U.erase u))).sum) -
        3 * ((U.erase u).card : ℤ)) -
      (9 * (pc.paths.length : ℤ) +
        (pathPhiWeight A_pts U Pu + (rest.map (pathPhiWeight A_pts U)).sum) - 3 * (U.card : ℤ)) = _
    rw [hSumPhi_rest, hPhi_Pu_eq_L (U.erase u), hPhi_Pu_eq_L U]
    omega
  have hu_not_U' : L.head hL_ne ∉ U.erase u := by rw [hL_hd]; simp
  have hu_in_U : L.head hL_ne ∈ U := by rw [hL_hd]; exact hu
  have hShort_new0 : shortActInd (U.erase u) L = 0 := by
    unfold shortActInd
    exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hall hL_ne).1 hu_not_U'
  have hLong_new0 : long5ActInd (U.erase u) L = 0 := by
    unfold long5ActInd
    exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hall hL_ne).1 hu_not_U'
  have hShort_old_le1 : shortActInd U L ≤ 1 := (shortActInd_bounds U L).2
  have hLong_old_ge0 : 0 ≤ long5ActInd U L := (long5ActInd_bounds U L).1
  -- Evaluate W_new - W_old across (p ∈ U) vs (p ∉ U)
  have hW_diff_le3 : pathWStar A_pts (U.erase u) L - pathWStar A_pts U L ≤ 3 := by
    by_cases hpU : p ∈ U
    · have hpU' : L.getLast hL_ne ∈ U.erase u := by
        rw [hL_lt]; exact mem_erase.mpr ⟨hp_ne_u, hpU⟩
      rw [pathWStar_of_both_mem_U A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hpU),
        pathWStar_of_head_notMem_last_mem A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU']
      have := endPsi_le_three A_pts ∅ L
      omega
    · have hpU' : L.getLast hL_ne ∉ U.erase u := by
        rw [hL_lt]; intro h; exact hpU (erase_subset u U h)
      rw [pathWStar_of_head_mem_last_notMem A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hpU)]
      by_cases hA : u ∈ A_pts ∨ p ∈ A_pts
      · rw [pathWStar_eq_neg_six A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU'
          (by rwa [hL_hd, hL_lt])]
        have := neg_three_le_endPsi A_pts ∅ L.reverse
        omega
      · push Not at hA
        rcases hA with ⟨huA, hpA⟩
        by_cases hlen2 : L.length = 2
        · obtain ⟨x, y, hL_def⟩ : ∃ x y, L = [x, y] := by
            dsimp only [L] at hlen2 ⊢
            rcases h : pathFrom pc hEnd u hu with _ | ⟨x, _ | ⟨y, _ | tl⟩⟩
            · rw [h] at hlen2; simp at hlen2
            · rw [h] at hlen2; simp at hlen2
            · exact ⟨x, y, rfl⟩
            · rw [h] at hlen2; simp at hlen2
          have hxy := head_getLast_of_eq hL_ne (List.cons_ne_nil x [y]) hL_def
          have hx : x = u := hxy.1.symm.trans hL_hd
          have hy : y = p := hxy.2.symm.trans hL_lt
          subst x y
          have hu_not_er : u ∉ U.erase u := by simp
          have hp_not_er : p ∉ U.erase u := by rw [← hL_lt]; exact hpU'
          rw [hL_def, pathWStar_len_two_frozen_nonA A_pts (U.erase u) hu_not_er hp_not_er huA hpA]
          have hrev0 : endPsi A_pts ∅ ([u, p] : List (Fin N)).reverse = 0 := by
            change endPsi A_pts ∅ [p, u] = 0
            dsimp [endPsi]; simp [hpA, huA]
          rw [hrev0]; omega
        · rw [pathWStar_eq_add_endPsi A_pts (U.erase u) hL2 hL_ne
              (by rw [hL_hd, hL_lt]; exact fun h => h.2.2.elim huA hpA)
              (fun h => hlen2 h.1),
            endPsi_of_head_notMem_U A_pts (U.erase u) hL_ne hu_not_U']
          have hLr : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL_ne
          have hhr : L.reverse.head hLr ∉ U.erase u := by rw [List.head_reverse hLr]; exact hpU'
          rw [endPsi_of_head_notMem_U A_pts (U.erase u) hLr hhr]
          have := endPsi_le_three A_pts ∅ L
          omega
  have hW_diff_inA : u ∈ A_pts → pathWStar A_pts (U.erase u) L - pathWStar A_pts U L ≤ -3 := by
    intro huA
    by_cases hpU : p ∈ U
    · have hpU' : L.getLast hL_ne ∈ U.erase u := by
        rw [hL_lt]; exact mem_erase.mpr ⟨hp_ne_u, hpU⟩
      rw [pathWStar_of_both_mem_U A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hpU),
        pathWStar_of_head_notMem_last_mem A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU']
      obtain ⟨x, n1, tl, hL_def⟩ : ∃ x n1 tl, L = x :: n1 :: tl := by
        dsimp only [L] at hL2 ⊢
        rcases h : pathFrom pc hEnd u hu with _ | ⟨x, _ | ⟨n1, tl⟩⟩
        · rw [h] at hL2; simp at hL2
        · rw [h] at hL2; simp at hL2
        · exact ⟨x, n1, tl, rfl⟩
      have hx : x = u := (head_getLast_of_eq hL_ne (List.cons_ne_nil x (n1 :: tl)) hL_def).1.symm.trans hL_hd
      subst x; rw [hL_def]; dsimp [endPsi]; simp [huA]
    · have hpU' : L.getLast hL_ne ∉ U.erase u := by
        rw [hL_lt]; intro h; exact hpU (erase_subset u U h)
      rw [pathWStar_of_head_mem_last_notMem A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hpU),
        pathWStar_eq_neg_six A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU' (Or.inl (hL_hd ▸ huA))]
      have := neg_three_le_endPsi A_pts ∅ L.reverse
      omega
  refine ⟨hEnd', by omega, ?_, fun huA => by have := hW_diff_inA huA; omega, ?_, ?_⟩
  · -- Phi_chain ≤ Phi_chain + 7
    have hPhi_diff :
        pathPhiWeight A_pts (U.erase u) L - pathPhiWeight A_pts U L ≤ 4 := by
      dsimp [pathPhiWeight]
      rw [hShort_new0, hLong_new0]
      omega
    omega
  · -- goodToFreeze u => Δ E_star ≤ 3 and zero new IsBadHalfShort
    intro hgood
    have hW_good : pathWStar A_pts (U.erase u) L - pathWStar A_pts U L ≤ 0 := by
      dsimp [goodToFreeze] at hgood
      rcases hgood with huA | ⟨hp_notU, hpA⟩ | ⟨h3, hn1_match⟩
      · have := hW_diff_inA huA; omega
      · have hpU' : L.getLast hL_ne ∉ U.erase u := by
          rw [hL_lt]; intro h; exact hp_notU (erase_subset u U h)
        rw [pathWStar_of_head_mem_last_notMem A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hp_notU),
          pathWStar_eq_neg_six A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU' (Or.inr (hL_lt ▸ hpA))]
        have hLr2 : 2 ≤ L.reverse.length := by simpa using hL2
        rcases hLr_def : L.reverse with _ | ⟨r0, _ | ⟨r1, rtl⟩⟩
        · simp [hLr_def] at hLr2
        · simp [hLr_def] at hLr2
        · have hr0 : r0 = p := by
            have := List.head_reverse (List.reverse_ne_nil_iff.mpr hL_ne)
            simpa [hLr_def, hL_lt] using this
          subst r0
          change p ∈ A_pts at hpA
          dsimp [endPsi]; simp [hpA]
      · by_cases huA : u ∈ A_pts
        · have := hW_diff_inA huA; omega
        · have h3L : 3 ≤ L.length := h3
          have hEndL_le0 : endPsi A_pts ∅ L ≤ 0 := by
            obtain ⟨x, n1, tl, hL_def, hn1A⟩ :
                ∃ x n1 tl, L = x :: n1 :: tl ∧ n1 ∉ A_pts := by
              dsimp only [L]
              rcases h : pathFrom pc hEnd u hu with _ | ⟨x, _ | ⟨n1, tl⟩⟩
              · rw [h] at h3; simp at h3
              · rw [h] at h3; simp at h3
              · rw [h] at hn1_match; exact ⟨x, n1, tl, rfl, hn1_match⟩
            have hx : x = u :=
              (head_getLast_of_eq hL_ne (List.cons_ne_nil x (n1 :: tl)) hL_def).1.symm.trans hL_hd
            subst x
            rw [hL_def]
            exact (endPsi_nonA_nonA_bounds A_pts ∅ u n1 tl huA hn1A).2
          by_cases hpU : p ∈ U
          · have hpU_L : L.getLast hL_ne ∈ U.erase u := by
              rw [hL_lt]; exact mem_erase.mpr ⟨hp_ne_u, hpU⟩
            rw [pathWStar_of_both_mem_U A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hpU),
              pathWStar_of_head_notMem_last_mem A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU_L]
            omega
          · have hpU' : L.getLast hL_ne ∉ U.erase u := by
              rw [hL_lt]; intro h; exact hpU (erase_subset u U h)
            rw [pathWStar_of_head_mem_last_notMem A_pts U hL2 hL_ne hu_in_U (hL_lt ▸ hpU)]
            by_cases hpA : p ∈ A_pts
            · rw [pathWStar_eq_neg_six A_pts (U.erase u) hL2 hL_ne hu_not_U' hpU'
                (Or.inr (hL_lt ▸ hpA))]
              have := neg_three_le_endPsi A_pts ∅ L.reverse
              omega
            · have hlen_ne2 : L.length ≠ 2 := by omega
              rw [pathWStar_eq_add_endPsi A_pts (U.erase u) hL2 hL_ne
                  (by rw [hL_hd, hL_lt]; exact fun h => h.2.2.elim huA hpA)
                  (fun h => hlen_ne2 h.1),
                endPsi_of_head_notMem_U A_pts (U.erase u) hL_ne hu_not_U']
              have hLr : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL_ne
              have hhr : L.reverse.head hLr ∉ U.erase u := by
                rw [List.head_reverse hLr]; exact hpU'
              rw [endPsi_of_head_notMem_U A_pts (U.erase u) hLr hhr]
              omega
    refine ⟨by omega, fun P hP_in hbad' => ?_⟩
    by_cases hPPu : P = Pu
    · subst P
      exfalso
      rcases hbad' with ⟨hPlen2, hP_ne', hcase⟩
      have hLlen2 : L.length = 2 := hLu_len.trans hPlen2
      have hPu_r_ne : Pu.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP_ne'
      have hEnds_Pu : (Pu.head hP_ne' = u ∧ Pu.getLast hP_ne' = p) ∨
          (Pu.head hP_ne' = p ∧ Pu.getLast hP_ne' = u) := by
        rcases hLu_or with hEq | hEq
        · left
          have heq := head_getLast_of_eq hL_ne hP_ne' hEq
          exact ⟨heq.1.symm.trans hL_hd, heq.2.symm.trans hL_lt⟩
        · right
          have h1 : Pu.reverse.head hPu_r_ne = Pu.getLast hP_ne' := List.head_reverse hPu_r_ne
          have h2 : Pu.reverse.getLast hPu_r_ne = Pu.head hP_ne' := List.getLast_reverse hPu_r_ne
          have heq := head_getLast_of_eq hL_ne hPu_r_ne hEq
          exact ⟨h2.symm.trans (heq.2.symm.trans hL_lt), h1.symm.trans (heq.1.symm.trans hL_hd)⟩
      dsimp [goodToFreeze] at hgood
      rcases hgood with huA | ⟨hp_notU, _⟩ | ⟨h3, _⟩
      · rcases hEnds_Pu with ⟨hhd, hlt⟩ | ⟨hhd, hlt⟩ <;> rcases hcase with h1 | h2
        · exact (mem_erase.mp (hhd ▸ h1.1)).1 rfl
        · exact h2.2.2 (hhd ▸ huA)
        · exact h1.2.2 (hlt ▸ huA)
        · exact (mem_erase.mp (hlt ▸ h2.1)).1 rfl
      · change p ∉ U at hp_notU
        rcases hEnds_Pu with ⟨hhd, hlt⟩ | ⟨hhd, hlt⟩ <;> rcases hcase with h1 | h2
        · exact (mem_erase.mp (hhd ▸ h1.1)).1 rfl
        · exact hp_notU (erase_subset u U (hlt ▸ h2.1))
        · exact hp_notU (erase_subset u U (hhd ▸ h1.1))
        · exact (mem_erase.mp (hlt ▸ h2.1)).1 rfl
      · change 3 ≤ L.length at h3; omega
    · exact (hRestInv P ((h1_mem P).mpr ⟨hP_in, hPPu⟩)).2.2.mp hbad'
  · -- General IsBadHalfShort tracking for single freeze
    intro P hP_in hbad'
    by_cases hPPu : P = Pu
    · subst P
      right
      rcases hbad' with ⟨_, hP_ne', hcase⟩
      have hPu_r_ne : Pu.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP_ne'
      have hEnds_Pu : (Pu.head hP_ne' = u ∧ Pu.getLast hP_ne' = p) ∨
          (Pu.head hP_ne' = p ∧ Pu.getLast hP_ne' = u) := by
        rcases hLu_or with hEq | hEq
        · left
          have heq := head_getLast_of_eq hL_ne hP_ne' hEq
          exact ⟨heq.1.symm.trans hL_hd, heq.2.symm.trans hL_lt⟩
        · right
          have h1 : Pu.reverse.head hPu_r_ne = Pu.getLast hP_ne' := List.head_reverse hPu_r_ne
          have h2 : Pu.reverse.getLast hPu_r_ne = Pu.head hP_ne' := List.getLast_reverse hPu_r_ne
          have heq := head_getLast_of_eq hL_ne hPu_r_ne hEq
          exact ⟨h2.symm.trans (heq.2.symm.trans hL_lt), h1.symm.trans (heq.1.symm.trans hL_hd)⟩
      have hp_in_Pu : p ∈ Pu := partnerOf_mem_path pc hEnd hu hPu_in huPu
      refine ⟨huPu, hp_in_Pu, ?_⟩
      change p ∈ U.erase u
      rcases hEnds_Pu with ⟨hhd, hlt⟩ | ⟨hhd, hlt⟩ <;> rcases hcase with h1 | h2
      · exfalso; exact (mem_erase.mp (hhd ▸ h1.1)).1 rfl
      · exact hlt ▸ h2.1
      · exact hhd ▸ h1.1
      · exfalso; exact (mem_erase.mp (hlt ▸ h2.1)).1 rfl
    · exact Or.inl ((hRestInv P ((h1_mem P).mpr ⟨hP_in, hPPu⟩)).2.2.mp hbad')

theorem freeze_closed_pair {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (hpart : partnerOf pc hEnd u hu = v)
    (h3 : 3 ≤ (pathFrom pc hEnd u hu).length) :
    let U' := (U.erase u).erase v
    IsEndpointSet pc U' ∧
    (∀ P ∈ pc.paths, IsBadHalfShort A_pts U' P → IsBadHalfShort A_pts U P) ∧
    ((u ∈ A_pts ∨ v ∈ A_pts) →
      E_star A_pts pc U' ≤ E_star A_pts pc U ∧
      Phi_chain A_pts pc U' ≤ Phi_chain A_pts pc U) ∧
    ((goodToFreeze A_pts pc hEnd u hu ∧ goodToFreeze A_pts pc hEnd v hv) →
      E_star A_pts pc U' ≤ E_star A_pts pc U + 6 ∧
      Phi_chain A_pts pc U' ≤ Phi_chain A_pts pc U + 6) := by
  let U' := (U.erase u).erase v
  have hEnd' : IsEndpointSet pc U' := hEnd.mono (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have huv_ne : u ≠ v := fun h => partnerOf_ne_self pc hGe2 hEnd hu (hpart.trans h.symm)
  obtain ⟨Pu, hPu_in, hPu_ne, hu_end⟩ := hEnd.1 u hu
  have huPu : u ∈ Pu := hu_end.elim (fun h => h ▸ List.head_mem hPu_ne) (fun h => h ▸ List.getLast_mem hPu_ne)
  obtain ⟨hLu_or, hLu_cost, _, hLu_len, hLu_ends⟩ := pathFrom_spec pc hEnd hu hPu_in huPu
  let L := pathFrom pc hEnd u hu
  have hLv_eq : pathFrom pc hEnd v hv = L.reverse :=
    pathFrom_partner_eq_reverse pc hGe2 hEnd hu hv hpart
  have hL3 : 3 ≤ L.length := h3
  have hL2 : 2 ≤ L.length := by omega
  have hL_ne : L ≠ [] := hLu_cost.1
  have hL_hd : L.head hL_ne = u := (hLu_ends hL_ne).1
  have hL_lt : L.getLast hL_ne = v := (hLu_ends hL_ne).2.trans hpart
  obtain ⟨_, _, h1_mem, _, h1_disj, _, h1_sum⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hPu_in
  let rest := pc.paths.erase Pu
  have hvPu : v ∈ Pu := hpart ▸ partnerOf_mem_path pc hEnd hu hPu_in huPu
  have hRestInv : ∀ R ∈ rest,
      pathWStar A_pts U' R = pathWStar A_pts U R ∧
      pathPhiWeight A_pts U' R = pathPhiWeight A_pts U R ∧
      (IsBadHalfShort A_pts U' R ↔ IsBadHalfShort A_pts U R) := by
    intro R hR
    have hR_in : R ∈ pc.paths := ((h1_mem R).mp hR).1
    have hR_ne : R ≠ [] := (pc.all_costOne R hR_in).1
    have hR2 : 2 ≤ R.length := hGe2 R hR_in
    have hu_not_R : u ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R hR) (List.mem_toFinset.mpr huPu) (List.mem_toFinset.mpr h)
    have hv_not_R : v ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R hR) (List.mem_toFinset.mpr hvPu) (List.mem_toFinset.mpr h)
    have hhd_iff : R.head hR_ne ∈ U' ↔ R.head hR_ne ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨fun hEq => hv_not_R (hEq ▸ List.head_mem hR_ne),
        fun hEq => hu_not_R (hEq ▸ List.head_mem hR_ne), h⟩⟩
    have hlt_iff : R.getLast hR_ne ∈ U' ↔ R.getLast hR_ne ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨fun hEq => hv_not_R (hEq ▸ List.getLast_mem hR_ne),
        fun hEq => hu_not_R (hEq ▸ List.getLast_mem hR_ne), h⟩⟩
    obtain ⟨hw, _, _, hphi, hbad⟩ := untouched_path_invariants A_pts U' U hR2 hR_ne hhd_iff hlt_iff
    exact ⟨hw, hphi, hbad⟩
  have hCardU' : U'.card + 2 = U.card := by
    have hv_er : v ∈ U.erase u := mem_erase.mpr ⟨huv_ne.symm, hv⟩
    have h1 := Finset.card_erase_add_one hv_er
    have h2 := Finset.card_erase_add_one hu
    dsimp [U']; omega
  have hW_Pu_eq_L : ∀ U₀, pathWStar A_pts U₀ Pu = pathWStar A_pts U₀ L := by
    intro U₀; dsimp only [L]; rcases hLu_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathWStar_reverse]]
  have hPhi_Pu_eq_L : ∀ U₀, pathPhiWeight A_pts U₀ Pu = pathPhiWeight A_pts U₀ L := by
    intro U₀; dsimp only [L]; rcases hLu_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathPhiWeight_reverse]]
  have hDeltaE :
      E_star A_pts pc U' - E_star A_pts pc U = pathWStar A_pts U' L - pathWStar A_pts U L + 6 := by
    dsimp [E_star]
    rw [h1_sum (pathWStar A_pts U'), h1_sum (pathWStar A_pts U)]
    change (9 * (pc.paths.length : ℤ) +
        (pathWStar A_pts U' Pu + (rest.map (pathWStar A_pts U')).sum) - 3 * (U'.card : ℤ)) -
      (9 * (pc.paths.length : ℤ) +
        (pathWStar A_pts U Pu + (rest.map (pathWStar A_pts U)).sum) - 3 * (U.card : ℤ)) = _
    rw [List.map_congr_left (fun R hR => (hRestInv R hR).1), hW_Pu_eq_L U', hW_Pu_eq_L U]
    omega
  have hDeltaPhi :
      Phi_chain A_pts pc U' - Phi_chain A_pts pc U =
        pathPhiWeight A_pts U' L - pathPhiWeight A_pts U L + 6 := by
    dsimp [Phi_chain]
    rw [h1_sum (pathPhiWeight A_pts U'), h1_sum (pathPhiWeight A_pts U)]
    change (9 * (pc.paths.length : ℤ) +
        (pathPhiWeight A_pts U' Pu + (rest.map (pathPhiWeight A_pts U')).sum) - 3 * (U'.card : ℤ)) -
      (9 * (pc.paths.length : ℤ) +
        (pathPhiWeight A_pts U Pu + (rest.map (pathPhiWeight A_pts U)).sum) - 3 * (U.card : ℤ)) = _
    rw [List.map_congr_left (fun R hR => (hRestInv R hR).2.1), hPhi_Pu_eq_L U', hPhi_Pu_eq_L U]
    omega
  have hu_not_U' : L.head hL_ne ∉ U' := by rw [hL_hd]; dsimp [U']; simp
  have hv_not_U' : L.getLast hL_ne ∉ U' := by rw [hL_lt]; dsimp [U']; simp
  have hW_old0 : pathWStar A_pts U L = 0 :=
    pathWStar_of_both_mem_U A_pts U hL2 hL_ne (hL_hd ▸ hu) (hL_lt ▸ hv)
  have hShort_old0 : shortActInd U L = 0 := by
    unfold shortActInd
    exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen (by omega)
  have hShort_new0 : shortActInd U' L = 0 := by
    unfold shortActInd
    exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hall hL_ne).1 hu_not_U'
  have hLong_new0 : long5ActInd U' L = 0 := by
    unfold long5ActInd
    exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hall hL_ne).1 hu_not_U'
  have hLong_old_ge0 : 0 ≤ long5ActInd U L := (long5ActInd_bounds U L).1
  dsimp only [U'] at hDeltaE hDeltaPhi
  refine ⟨hEnd', ?_, ?_, ?_⟩
  · intro P hP_in hbad'
    by_cases hPPu : P = Pu
    · subst P
      have hPu3 : 3 ≤ Pu.length := hLu_len ▸ h3
      exact absurd hbad'.1 (by omega)
    · exact (hRestInv P ((h1_mem P).mpr ⟨hP_in, hPPu⟩)).2.2.mp hbad'
  · intro hA
    have hW_new : pathWStar A_pts U' L = -6 :=
      pathWStar_eq_neg_six A_pts U' hL2 hL_ne hu_not_U' hv_not_U' (by rwa [hL_hd, hL_lt])
    have hPhi_diff : pathPhiWeight A_pts U' L - pathPhiWeight A_pts U L ≤ -6 := by
      dsimp [pathPhiWeight]
      rw [hW_new, hW_old0, hShort_new0, hLong_new0, hShort_old0]
      omega
    dsimp only [U'] at hW_new hPhi_diff ⊢
    exact ⟨by omega, by omega⟩
  · rintro ⟨hgu, hgv⟩
    by_cases hA : u ∈ A_pts ∨ v ∈ A_pts
    · have hW_new : pathWStar A_pts U' L = -6 :=
        pathWStar_eq_neg_six A_pts U' hL2 hL_ne hu_not_U' hv_not_U' (by rwa [hL_hd, hL_lt])
      have hPhi_diff : pathPhiWeight A_pts U' L - pathPhiWeight A_pts U L ≤ -6 := by
        dsimp [pathPhiWeight]; rw [hW_new, hW_old0, hShort_new0, hLong_new0, hShort_old0]; omega
      dsimp only [U'] at hW_new hPhi_diff ⊢
      exact ⟨by omega, by omega⟩
    · push Not at hA
      rcases hA with ⟨huA, hvA⟩
      have hEndL_le0 : endPsi A_pts ∅ L ≤ 0 := by
        dsimp [goodToFreeze] at hgu
        rcases hgu with h1 | ⟨h1, _⟩ | ⟨_, hm⟩
        · exact absurd h1 huA
        · exact absurd (hpart ▸ hv) h1
        · obtain ⟨x, n1, tl, hL_def, hn1A⟩ :
              ∃ x n1 tl, L = x :: n1 :: tl ∧ n1 ∉ A_pts := by
            dsimp only [L]
            rcases h : pathFrom pc hEnd u hu with _ | ⟨x, _ | ⟨n1, tl⟩⟩
            · rw [h] at h3; simp at h3
            · rw [h] at h3; simp at h3
            · rw [h] at hm; exact ⟨x, n1, tl, rfl, hm⟩
          have hx : x = u :=
            (head_getLast_of_eq hL_ne (List.cons_ne_nil x (n1 :: tl)) hL_def).1.symm.trans hL_hd
          subst x
          rw [hL_def]
          exact (endPsi_nonA_nonA_bounds A_pts ∅ u n1 tl huA hn1A).2
      have hEndLr_le0 : endPsi A_pts ∅ L.reverse ≤ 0 := by
        dsimp [goodToFreeze] at hgv
        have hvu : partnerOf pc hEnd v hv = u := partnerOf_symm pc hEnd hu hv hpart
        rcases hgv with h1 | ⟨h1, _⟩ | ⟨h3v, hm⟩
        · exact absurd h1 hvA
        · exact absurd (hvu ▸ hu) h1
        · rw [hLv_eq] at h3v hm
          rcases hLr_def : L.reverse with _ | ⟨x, _ | ⟨n1, tl⟩⟩
          · rw [hLr_def] at h3v; simp at h3v
          · rw [hLr_def] at h3v; simp at h3v
          · have hLr_ne : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL_ne
            have hx : x = v :=
              (head_getLast_of_eq hLr_ne (List.cons_ne_nil x (n1 :: tl)) hLr_def).1.symm.trans
                ((List.head_reverse hLr_ne).trans hL_lt)
            subst x
            rw [hLr_def] at hm
            exact (endPsi_nonA_nonA_bounds A_pts ∅ v n1 tl hvA hm).2
      have hW_new_le0 : pathWStar A_pts U' L ≤ 0 := by
        rw [pathWStar_eq_add_endPsi A_pts U' hL2 hL_ne
            (by rw [hL_hd, hL_lt]; exact fun h => h.2.2.elim huA hvA)
            (fun h => absurd h.1 (by omega)),
          endPsi_of_head_notMem_U A_pts U' hL_ne hu_not_U']
        have hLr_ne : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL_ne
        have hhr : L.reverse.head hLr_ne ∉ U' := by rw [List.head_reverse hLr_ne]; exact hv_not_U'
        rw [endPsi_of_head_notMem_U A_pts U' hLr_ne hhr]
        omega
      have hPhi_diff : pathPhiWeight A_pts U' L - pathPhiWeight A_pts U L ≤ 0 := by
        dsimp [pathPhiWeight]; rw [hW_old0, hShort_new0, hLong_new0, hShort_old0]; omega
      dsimp only [U'] at hW_new_le0 hPhi_diff ⊢
      exact ⟨by omega, by omega⟩

lemma freeze_closed_pair_first_phi {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (hpart : partnerOf pc hEnd u hu = v)
    (h3 : 3 ≤ (pathFrom pc hEnd u hu).length)
    (huA : u ∉ A_pts) (hvA : v ∉ A_pts)
    (hgu : goodToFreeze A_pts pc hEnd u hu)
    (hgv : goodToFreeze A_pts pc hEnd v hv) :
    (∃ m : Fin N, m ∉ A_pts ∧ pathFrom pc hEnd u hu = [u, m, v] ∧
      Phi_chain A_pts pc (U.erase u) ≤ Phi_chain A_pts pc U + 3) ∨
    Phi_chain A_pts pc (U.erase u) ≤ Phi_chain A_pts pc U + 2 := by
  have huv_ne : u ≠ v := fun h => partnerOf_ne_self pc hGe2 hEnd hu (hpart.trans h.symm)
  obtain ⟨Pu, hPu_in, hPu_ne, hu_end⟩ := hEnd.1 u hu
  have huPu : u ∈ Pu := hu_end.elim (fun h => h ▸ List.head_mem hPu_ne) (fun h => h ▸ List.getLast_mem hPu_ne)
  obtain ⟨hLu_or, hLu_cost, _, _, hLu_ends⟩ := pathFrom_spec pc hEnd hu hPu_in huPu
  let L := pathFrom pc hEnd u hu
  have hLv_eq : pathFrom pc hEnd v hv = L.reverse :=
    pathFrom_partner_eq_reverse pc hGe2 hEnd hu hv hpart
  have hL3 : 3 ≤ L.length := h3
  have hL2 : 2 ≤ L.length := by omega
  have hL_ne : L ≠ [] := hLu_cost.1
  have hL_hd : L.head hL_ne = u := (hLu_ends hL_ne).1
  have hL_lt : L.getLast hL_ne = v := (hLu_ends hL_ne).2.trans hpart
  obtain ⟨_, _, h1_mem, _, h1_disj, _, h1_sum⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hPu_in
  let rest := pc.paths.erase Pu
  have hRestPhi : ∀ R ∈ rest, pathPhiWeight A_pts (U.erase u) R = pathPhiWeight A_pts U R := by
    intro R hR
    have hR_in : R ∈ pc.paths := ((h1_mem R).mp hR).1
    have hR_ne : R ≠ [] := (pc.all_costOne R hR_in).1
    have hu_not_R : u ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R hR) (List.mem_toFinset.mpr huPu) (List.mem_toFinset.mpr h)
    have hhd_iff : R.head hR_ne ∈ U.erase u ↔ R.head hR_ne ∈ U :=
      mem_erase.trans (and_iff_right (fun hEq => hu_not_R (hEq ▸ List.head_mem hR_ne)))
    have hlt_iff : R.getLast hR_ne ∈ U.erase u ↔ R.getLast hR_ne ∈ U :=
      mem_erase.trans (and_iff_right (fun hEq => hu_not_R (hEq ▸ List.getLast_mem hR_ne)))
    exact (untouched_path_invariants A_pts (U.erase u) U (hGe2 R hR_in) hR_ne hhd_iff hlt_iff).2.2.2.1
  have hCardU : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
  have hPhi_Pu_eq_L : ∀ U₀, pathPhiWeight A_pts U₀ Pu = pathPhiWeight A_pts U₀ L := by
    intro U₀; dsimp only [L]; rcases hLu_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathPhiWeight_reverse]]
  have hDeltaPhi :
      Phi_chain A_pts pc (U.erase u) - Phi_chain A_pts pc U =
        pathPhiWeight A_pts (U.erase u) L - pathPhiWeight A_pts U L + 3 := by
    dsimp [Phi_chain]
    rw [h1_sum (pathPhiWeight A_pts (U.erase u)), h1_sum (pathPhiWeight A_pts U)]
    change (9 * (pc.paths.length : ℤ) +
        (pathPhiWeight A_pts (U.erase u) Pu + (rest.map (pathPhiWeight A_pts (U.erase u))).sum) -
        3 * ((U.erase u).card : ℤ)) -
      (9 * (pc.paths.length : ℤ) +
        (pathPhiWeight A_pts U Pu + (rest.map (pathPhiWeight A_pts U)).sum) - 3 * (U.card : ℤ)) = _
    rw [List.map_congr_left hRestPhi, hPhi_Pu_eq_L (U.erase u), hPhi_Pu_eq_L U]
    omega
  have hu_not_U' : L.head hL_ne ∉ U.erase u := by rw [hL_hd]; simp
  have hv_in_U' : L.getLast hL_ne ∈ U.erase u := by
    rw [hL_lt]; exact mem_erase.mpr ⟨huv_ne.symm, hv⟩
  have hW_old : pathWStar A_pts U L = 0 :=
    pathWStar_of_both_mem_U A_pts U hL2 hL_ne (hL_hd ▸ hu) (hL_lt ▸ hv)
  have hW_new : pathWStar A_pts (U.erase u) L = endPsi A_pts ∅ L :=
    pathWStar_of_head_notMem_last_mem A_pts (U.erase u) hL2 hL_ne hu_not_U' hv_in_U'
  have hS_old : shortActInd U L = 0 := by
    unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen (by omega)
  have hS_new : shortActInd (U.erase u) L = 0 := by
    unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hall hL_ne).1 hu_not_U'
  have hL5_new : long5ActInd (U.erase u) L = 0 := by
    unfold long5ActInd; exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hall hL_ne).1 hu_not_U'
  -- Extract n1_u ∉ A_pts from hgu
  have hn1u : ∃ n1 tl, L = u :: n1 :: tl ∧ n1 ∉ A_pts := by
    dsimp [goodToFreeze] at hgu
    rcases hgu with h1 | ⟨h1, _⟩ | ⟨_, hm⟩
    · exact absurd h1 huA
    · exact absurd (hpart ▸ hv) h1
    · obtain ⟨x, n1, tl, hL_def, hn1A⟩ :
          ∃ x n1 tl, L = x :: n1 :: tl ∧ n1 ∉ A_pts := by
        dsimp only [L]
        rcases h : pathFrom pc hEnd u hu with _ | ⟨x, _ | ⟨n1, tl⟩⟩
        · rw [h] at h3; simp at h3
        · rw [h] at h3; simp at h3
        · rw [h] at hm; exact ⟨x, n1, tl, rfl, hm⟩
      have hx : x = u :=
        (head_getLast_of_eq hL_ne (List.cons_ne_nil x (n1 :: tl)) hL_def).1.symm.trans hL_hd
      subst x
      exact ⟨n1, tl, hL_def, hn1A⟩
  rcases hn1u with ⟨n1, tl, hL_def, hn1A⟩
  rcases tl with _ | ⟨w2, tl2⟩
  · rw [hL_def] at hL3; simp at hL3
  · rcases tl2 with _ | ⟨w3, tl3⟩
    · -- L.length = 3: L = [u, n1, w2], and w2 = L.getLast = v!
      have hw2 : w2 = v :=
        (head_getLast_of_eq hL_ne (List.cons_ne_nil u [n1, w2]) hL_def).2.symm.trans hL_lt
      subst w2
      left
      refine ⟨n1, hn1A, hL_def, ?_⟩
      have hEnd0 : endPsi A_pts ∅ L = 0 := by rw [hL_def]; dsimp [endPsi]; simp [huA, hn1A]
      have hL5_ge0 : 0 ≤ long5ActInd U L := (long5ActInd_bounds U L).1
      have : pathPhiWeight A_pts (U.erase u) L - pathPhiWeight A_pts U L ≤ 0 := by
        dsimp [pathPhiWeight]; rw [hW_new, hEnd0, hW_old, hS_new, hL5_new, hS_old]; omega
      omega
    · right
      rcases tl3 with _ | ⟨w4, tl4⟩
      · -- L.length = 4: L = [u, n1, w2, w3], so w3 = v and L.reverse = [v, w2, n1, u], hence w2 ∉ A_pts!
        have hw3 : w3 = v :=
          (head_getLast_of_eq hL_ne (List.cons_ne_nil u [n1, w2, w3]) hL_def).2.symm.trans hL_lt
        subst w3
        have hw2A : w2 ∉ A_pts := by
          dsimp [goodToFreeze] at hgv
          have hvu : partnerOf pc hEnd v hv = u := partnerOf_symm pc hEnd hu hv hpart
          rcases hgv with h1 | ⟨h1, _⟩ | ⟨_, hm⟩
          · exact absurd h1 hvA
          · exact absurd (hvu ▸ hu) h1
          · rw [hLv_eq, hL_def] at hm
            simpa using hm
        have hEnd_neg1 : endPsi A_pts ∅ L = -1 := by
          rw [hL_def]; dsimp [endPsi]; simp [huA, hn1A, hw2A]
        have hL5_ge0 : 0 ≤ long5ActInd U L := (long5ActInd_bounds U L).1
        have : pathPhiWeight A_pts (U.erase u) L - pathPhiWeight A_pts U L ≤ -1 := by
          dsimp [pathPhiWeight]; rw [hW_new, hEnd_neg1, hW_old, hS_new, hL5_new, hS_old]; omega
        omega
      · -- 5 ≤ L.length: long5ActInd U L = 1 and endPsi A_pts ∅ L ≤ 0!
        have h5 : 5 ≤ L.length := by simp [hL_def]
        have hL5_old1 : long5ActInd U L = 1 := by
          unfold long5ActInd
          exact ite_eq_left_iff.mpr fun hnot =>
            absurd ⟨h5, fun _ => ⟨hL_hd ▸ hu, hL_lt ▸ hv⟩⟩ hnot
        have hEnd_le0 : endPsi A_pts ∅ L ≤ 0 := by
          rw [hL_def]
          exact (endPsi_nonA_nonA_bounds A_pts ∅ u n1 (w2 :: w3 :: w4 :: tl4) huA hn1A).2
        have : pathPhiWeight A_pts (U.erase u) L - pathPhiWeight A_pts U L ≤ -1 := by
          dsimp [pathPhiWeight]; rw [hW_new, hW_old, hS_new, hL5_new, hS_old, hL5_old1]; omega
        omega

/-!
## Primitive 2: `op_merge_step`
-/

theorem op_merge_step {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {a b : Fin N} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hNotSame : partnerOf pc hEnd a ha ≠ b) (hEdge1 : c s(a, b) = 1) :
    ∃ (pc' : PathCover c S) (hEnd' : IsEndpointSet pc' ((U.erase a).erase b)),
      (∀ P' ∈ pc'.paths, 2 ≤ P'.length) ∧
      (∀ P' ∈ pc'.paths, (P' ∈ pc.paths ∧ a ∉ P' ∧ b ∉ P') ∨ 4 ≤ P'.length) ∧
      (∀ P' ∈ pc'.paths, IsBadHalfShort A_pts ((U.erase a).erase b) P' →
        P' ∈ pc.paths ∧ a ∉ P' ∧ b ∉ P' ∧ IsBadHalfShort A_pts U P') ∧
      (∀ x (hx' : x ∈ (U.erase a).erase b),
        partnerOf pc' hEnd' x hx' =
          if x = partnerOf pc hEnd a ha then partnerOf pc hEnd b hb
          else if x = partnerOf pc hEnd b hb then partnerOf pc hEnd a ha
          else partnerOf pc hEnd x (erase_subset _ _ (erase_subset _ _ hx'))) ∧
      (∀ x (hx' : x ∈ (U.erase a).erase b),
        x ≠ partnerOf pc hEnd a ha → x ≠ partnerOf pc hEnd b hb →
        partnerOf pc hEnd x (erase_subset _ _ (erase_subset _ _ hx')) ≠ a →
        partnerOf pc hEnd x (erase_subset _ _ (erase_subset _ _ hx')) ≠ b →
        goodToFreeze A_pts pc hEnd x (erase_subset _ _ (erase_subset _ _ hx')) →
        goodToFreeze A_pts pc' hEnd' x hx') ∧
      E_star A_pts pc' ((U.erase a).erase b) ≤ E_star A_pts pc U - 3 ∧
      Phi_chain A_pts pc' ((U.erase a).erase b) ≤ Phi_chain A_pts pc U - 1 ∧
      (partnerOf pc hEnd a ha ∉ U →
        Phi_chain A_pts pc' ((U.erase a).erase b) ≤ Phi_chain A_pts pc U - 2 ∧
        ((∃ m : Fin N, partnerOf pc hEnd a ha ∉ A_pts ∧ m ∉ A_pts ∧ a ∉ A_pts ∧
          pathFrom pc hEnd a ha = [a, m, partnerOf pc hEnd a ha]) →
          Phi_chain A_pts pc' ((U.erase a).erase b) ≤ Phi_chain A_pts pc U - 3)) := by
  classical
  let U' := (U.erase a).erase b
  obtain ⟨Pa, hPa_in, hPa_ne, ha_end⟩ := hEnd.1 a ha
  obtain ⟨Pb, hPb_in, hPb_ne, hb_end⟩ := hEnd.1 b hb
  have ha_mem : a ∈ Pa := ha_end.elim (fun h => h ▸ List.head_mem hPa_ne) (fun h => h ▸ List.getLast_mem hPa_ne)
  have hb_mem : b ∈ Pb := hb_end.elim (fun h => h ▸ List.head_mem hPb_ne) (fun h => h ▸ List.getLast_mem hPb_ne)
  obtain ⟨hFa_or, hFa_cost, hFa_fs, hFa_len, hFa_ends⟩ := pathFrom_spec pc hEnd ha hPa_in ha_mem
  obtain ⟨hFb_or, hFb_cost, hFb_fs, hFb_len, hFb_ends⟩ := pathFrom_spec pc hEnd hb hPb_in hb_mem
  let La := (pathFrom pc hEnd a ha).reverse
  let Lb := pathFrom pc hEnd b hb
  let pa := partnerOf pc hEnd a ha
  let pb := partnerOf pc hEnd b hb
  have hPa_ne_Pb : Pa ≠ Pb := by
    intro hEq
    subst hEq
    obtain ⟨_, hb_end_Pa⟩ := hEnd.2 b hb Pa hPa_in hb_mem
    obtain ⟨_, _, hpart_a⟩ := partnerOf_spec pc hEnd ha hPa_in ha_mem
    apply hNotSame
    rw [hpart_a]; dsimp [otherEnd]
    rcases ha_end with h1 | h1 <;> rcases hb_end_Pa with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · simp [h1, h2]
    · have hnot : a ≠ Pa.head hPa_ne := fun h => hab (h.trans h2.symm)
      simp [hnot, h2]
    · exact absurd (h1.trans h2.symm) hab
  have hLa_cost : IsCostOnePath c La := hFa_cost.reverse
  have hLa_ne : La ≠ [] := hLa_cost.1
  have hLb_ne : Lb ≠ [] := hFb_cost.1
  have hLa2 : 2 ≤ La.length := by
    dsimp [La]; rw [List.length_reverse, hFa_len]; exact hGe2 Pa hPa_in
  have hLb2 : 2 ≤ Lb.length := by
    dsimp [Lb]; rw [hFb_len]; exact hGe2 Pb hPb_in
  have hLa_fs : La.toFinset = Pa.toFinset := by
    dsimp [La]; rw [List.toFinset_reverse, hFa_fs]
  have hLa_hd : La.head hLa_ne = pa := by
    dsimp [La]; rw [List.head_reverse hLa_ne]; exact (hFa_ends hFa_cost.1).2
  have hLa_lt : La.getLast hLa_ne = a := by
    dsimp [La]; rw [List.getLast_reverse hLa_ne]; exact (hFa_ends hFa_cost.1).1
  have hLb_hd : Lb.head hLb_ne = b := (hFb_ends hLb_ne).1
  have hLb_lt : Lb.getLast hLb_ne = pb := (hFb_ends hLb_ne).2
  obtain ⟨h1_nd, h1_len, h1_mem, h1_pw, h1_disj, h1_un, h1_sum⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hPa_in
  have hPb_er1 : Pb ∈ pc.paths.erase Pa := (h1_mem Pb).mpr ⟨hPb_in, hPa_ne_Pb.symm⟩
  obtain ⟨_, h2_len, h2_mem, h2_pw, h2_disj, h2_un, h2_sum⟩ :=
    erase_nodup_props (pc.paths.erase Pa) h1_nd h1_pw hPb_er1
  have hDisjPaPb : Disjoint Pa.toFinset Pb.toFinset := h1_disj Pb hPb_er1
  have hDisjLaLb : Disjoint La.toFinset Lb.toFinset := by rwa [hLa_fs, hFb_fs]
  have hPab_cost : IsCostOnePath c (La ++ Lb) :=
    hLa_cost.append hFb_cost hDisjLaLb (by rw [hLa_lt, hLb_hd]; exact hEdge1)
  let Pab := La ++ Lb
  have hPab_ne : Pab ≠ [] := hPab_cost.1
  have hPab4 : 4 ≤ Pab.length := by dsimp [Pab]; rw [List.length_append]; omega
  have hPab_fs : Pab.toFinset = Pa.toFinset ∪ Pb.toFinset := by
    dsimp [Pab]; rw [List.toFinset_append, hLa_fs, hFb_fs]
  have hPab_hd : Pab.head hPab_ne = pa := (head_append_left La Lb hLa_ne).trans hLa_hd
  have hPab_lt : Pab.getLast hPab_ne = pb := (getLast_append_right La Lb hLb_ne).trans hLb_lt
  let rest := (pc.paths.erase Pa).erase Pb
  have hDisjPabRest : ∀ R ∈ rest, Disjoint Pab.toFinset R.toFinset := by
    intro R hR
    rw [hPab_fs, Finset.disjoint_union_left]
    exact ⟨h1_disj R ((h2_mem R).mp hR).1, h2_disj R hR⟩
  let pc' : PathCover c S :=
    { paths := Pab :: rest
      all_costOne := fun R hR => by
        rcases List.mem_cons.mp hR with rfl | hRr
        · exact hPab_cost
        · exact pc.all_costOne R ((h1_mem R).mp ((h2_mem R).mp hRr).1).1
      pairwise_disj := List.pairwise_cons.mpr ⟨hDisjPabRest, h2_pw⟩
      union_eq := by
        simp only [pathListUnion, hPab_fs]
        have hEqS : pathListUnion pc.paths = Pa.toFinset ∪ (Pb.toFinset ∪ pathListUnion rest) := by
          rw [h1_un, h2_un]
        rw [← pc.union_eq, hEqS, Finset.union_assoc] }
  have hU'_char : ∀ x ∈ U', (x ∈ Pa → x = pa) ∧ (x ∈ Pb → x = pb) := by
    intro x hx'
    have hxb : x ≠ b := (mem_erase.mp hx').1
    have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx').2).1
    have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
    obtain ⟨_, _, hpart_a⟩ := partnerOf_spec pc hEnd ha hPa_in ha_mem
    obtain ⟨_, _, hpart_b⟩ := partnerOf_spec pc hEnd hb hPb_in hb_mem
    constructor
    · intro hxPa
      obtain ⟨_, hx_end⟩ := hEnd.2 x hxU Pa hPa_in hxPa
      dsimp [pa]; rw [hpart_a]; dsimp [otherEnd]
      rcases ha_end with h1 | h1 <;> rcases hx_end with h2 | h2
      · exact absurd (h2.trans h1.symm) hxa
      · simp [h1, h2]
      · have hnot : a ≠ Pa.head hPa_ne := fun h => hxa (h2.trans h.symm)
        simp [hnot, h2]
      · exact absurd (h2.trans h1.symm) hxa
    · intro hxPb
      obtain ⟨_, hx_end⟩ := hEnd.2 x hxU Pb hPb_in hxPb
      dsimp [pb]; rw [hpart_b]; dsimp [otherEnd]
      rcases hb_end with h1 | h1 <;> rcases hx_end with h2 | h2
      · exact absurd (h2.trans h1.symm) hxb
      · simp [h1, h2]
      · have hnot : b ≠ Pb.head hPb_ne := fun h => hxb (h2.trans h.symm)
        simp [hnot, h2]
      · exact absurd (h2.trans h1.symm) hxb
  have hEnd' : IsEndpointSet pc' U' := by
    constructor
    · intro x hx'
      have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
      obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := hEnd.1 x hxU
      have hx_mem : x ∈ Px := hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
      by_cases hxPa : Px = Pa
      · subst hxPa
        exact ⟨Pab, List.mem_cons_self, hPab_ne, Or.inl ((hU'_char x hx').1 hx_mem |>.trans hPab_hd.symm)⟩
      · by_cases hxPb : Px = Pb
        · subst hxPb
          exact ⟨Pab, List.mem_cons_self, hPab_ne, Or.inr ((hU'_char x hx').2 hx_mem |>.trans hPab_lt.symm)⟩
        · have hPx_rest : Px ∈ rest := (h2_mem Px).mpr ⟨(h1_mem Px).mpr ⟨hPx_in, hxPa⟩, hxPb⟩
          exact ⟨Px, List.mem_cons_of_mem Pab hPx_rest, hPx_ne, hx_end⟩
    · intro x hx' R hR hxR
      have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
      rcases List.mem_cons.mp hR with rfl | hRr
      · have hxPab_fs : x ∈ Pa.toFinset ∪ Pb.toFinset := hPab_fs ▸ List.mem_toFinset.mpr hxR
        rcases mem_union.mp hxPab_fs with hxPa | hxPb
        · exact ⟨hPab_ne, Or.inl ((hU'_char x hx').1 (List.mem_toFinset.mp hxPa) |>.trans hPab_hd.symm)⟩
        · exact ⟨hPab_ne, Or.inr ((hU'_char x hx').2 (List.mem_toFinset.mp hxPb) |>.trans hPab_lt.symm)⟩
      · exact hEnd.2 x hxU R ((h1_mem R).mp ((h2_mem R).mp hRr).1).1 hxR
  have hpa_ne_pb : pa ≠ pb := by
    intro hEq
    have h_in_a : pa ∈ Pa.toFinset := List.mem_toFinset.mpr (partnerOf_mem_path pc hEnd ha hPa_in ha_mem)
    have h_in_b : pb ∈ Pb.toFinset := List.mem_toFinset.mpr (partnerOf_mem_path pc hEnd hb hPb_in hb_mem)
    exact Finset.disjoint_left.mp hDisjPaPb h_in_a (hEq ▸ h_in_b)
  have hpa_ne_a : pa ≠ a := partnerOf_ne_self pc hGe2 hEnd ha
  have hpa_ne_b : pa ≠ b := hNotSame
  have hpb_ne_b : pb ≠ b := partnerOf_ne_self pc hGe2 hEnd hb
  have hpb_ne_a : pb ≠ a := by
    intro hEq
    have h_in_b : pb ∈ Pb.toFinset := List.mem_toFinset.mpr (partnerOf_mem_path pc hEnd hb hPb_in hb_mem)
    exact Finset.disjoint_left.mp hDisjPaPb (List.mem_toFinset.mpr ha_mem) (hEq ▸ h_in_b)
  have hpa_iff : pa ∈ U' ↔ pa ∈ U := by
    dsimp [U']; simp only [mem_erase]
    exact ⟨fun h => h.2.2, fun h => ⟨hpa_ne_b, hpa_ne_a, h⟩⟩
  have hpb_iff : pb ∈ U' ↔ pb ∈ U := by
    dsimp [U']; simp only [mem_erase]
    exact ⟨fun h => h.2.2, fun h => ⟨hpb_ne_b, hpb_ne_a, h⟩⟩
  have hRestProps : ∀ R ∈ rest,
      R ∈ pc.paths ∧ a ∉ R ∧ b ∉ R ∧
      pathWStar A_pts U' R = pathWStar A_pts U R ∧
      pathPhiWeight A_pts U' R = pathPhiWeight A_pts U R ∧
      (IsBadHalfShort A_pts U' R ↔ IsBadHalfShort A_pts U R) := by
    intro R hR
    have hR_in : R ∈ pc.paths := ((h1_mem R).mp ((h2_mem R).mp hR).1).1
    have hR_ne : R ≠ [] := (pc.all_costOne R hR_in).1
    have ha_not_R : a ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R ((h2_mem R).mp hR).1)
        (List.mem_toFinset.mpr ha_mem) (List.mem_toFinset.mpr h)
    have hb_not_R : b ∉ R := fun h =>
      Finset.disjoint_left.mp (h2_disj R hR)
        (List.mem_toFinset.mpr hb_mem) (List.mem_toFinset.mpr h)
    have hhd_iff : R.head hR_ne ∈ U' ↔ R.head hR_ne ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨fun hEq => hb_not_R (hEq ▸ List.head_mem hR_ne),
        fun hEq => ha_not_R (hEq ▸ List.head_mem hR_ne), h⟩⟩
    have hlt_iff : R.getLast hR_ne ∈ U' ↔ R.getLast hR_ne ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨fun hEq => hb_not_R (hEq ▸ List.getLast_mem hR_ne),
        fun hEq => ha_not_R (hEq ▸ List.getLast_mem hR_ne), h⟩⟩
    obtain ⟨hw, _, _, hphi, hbad⟩ :=
      untouched_path_invariants A_pts U' U (hGe2 R hR_in) hR_ne hhd_iff hlt_iff
    exact ⟨hR_in, ha_not_R, hb_not_R, hw, hphi, hbad⟩
  have hLenPaths : pc'.paths.length + 1 = pc.paths.length := by
    change (Pab :: rest).length + 1 = pc.paths.length
    simp only [List.length_cons]; dsimp [rest]; omega
  have hCardU' : U'.card + 2 = U.card := by
    have hb_er : b ∈ U.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have c1 := Finset.card_erase_add_one hb_er
    have c2 := Finset.card_erase_add_one ha
    dsimp [U']; omega
  have hW_Pa_eq : pathWStar A_pts U Pa = pathWStar A_pts U La := by
    dsimp [La]; rw [pathWStar_reverse]
    rcases hFa_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathWStar_reverse]]
  have hW_Pb_eq : pathWStar A_pts U Pb = pathWStar A_pts U Lb := by
    dsimp [Lb]; rcases hFb_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathWStar_reverse]]
  have hPhi_Pa_eq : pathPhiWeight A_pts U Pa = pathPhiWeight A_pts U La := by
    dsimp [La]; rw [pathPhiWeight_reverse]
    rcases hFa_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathPhiWeight_reverse]]
  have hPhi_Pb_eq : pathPhiWeight A_pts U Pb = pathPhiWeight A_pts U Lb := by
    dsimp [Lb]; rcases hFb_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathPhiWeight_reverse]]
  have hDeltaE :
      E_star A_pts pc' U' - E_star A_pts pc U =
        pathWStar A_pts U' Pab - (pathWStar A_pts U La + pathWStar A_pts U Lb) - 3 := by
    dsimp [E_star]
    change (9 * ((Pab :: rest).length : ℤ) + ((Pab :: rest).map (pathWStar A_pts U')).sum - 3 * (U'.card : ℤ)) -
      (9 * (pc.paths.length : ℤ) + (pc.paths.map (pathWStar A_pts U)).sum - 3 * (U.card : ℤ)) = _
    rw [h1_sum (pathWStar A_pts U), h2_sum (pathWStar A_pts U)]
    simp only [List.map_cons, List.sum_cons]
    change (9 * ((Pab :: rest).length : ℤ) + (pathWStar A_pts U' Pab + (rest.map (pathWStar A_pts U')).sum) -
        3 * (U'.card : ℤ)) -
      (9 * (pc.paths.length : ℤ) + (pathWStar A_pts U Pa + (pathWStar A_pts U Pb + (rest.map (pathWStar A_pts U)).sum)) -
        3 * (U.card : ℤ)) = _
    rw [List.map_congr_left (fun R hR => (hRestProps R hR).2.2.2.1), hW_Pa_eq, hW_Pb_eq]
    have : (Pab :: rest).length + 1 = pc.paths.length := hLenPaths
    omega
  have hDeltaPhi :
      Phi_chain A_pts pc' U' - Phi_chain A_pts pc U =
        pathPhiWeight A_pts U' Pab - (pathPhiWeight A_pts U La + pathPhiWeight A_pts U Lb) - 3 := by
    dsimp [Phi_chain]
    change (9 * ((Pab :: rest).length : ℤ) + ((Pab :: rest).map (pathPhiWeight A_pts U')).sum - 3 * (U'.card : ℤ)) -
      (9 * (pc.paths.length : ℤ) + (pc.paths.map (pathPhiWeight A_pts U)).sum - 3 * (U.card : ℤ)) = _
    rw [h1_sum (pathPhiWeight A_pts U), h2_sum (pathPhiWeight A_pts U)]
    simp only [List.map_cons, List.sum_cons]
    change (9 * ((Pab :: rest).length : ℤ) + (pathPhiWeight A_pts U' Pab + (rest.map (pathPhiWeight A_pts U')).sum) -
        3 * (U'.card : ℤ)) -
      (9 * (pc.paths.length : ℤ) + (pathPhiWeight A_pts U Pa + (pathPhiWeight A_pts U Pb + (rest.map (pathPhiWeight A_pts U)).sum)) -
        3 * (U.card : ℤ)) = _
    rw [List.map_congr_left (fun R hR => (hRestProps R hR).2.2.2.2.1), hPhi_Pa_eq, hPhi_Pb_eq]
    have : (Pab :: rest).length + 1 = pc.paths.length := hLenPaths
    omega
  -- Evaluate old W(La) and W(Lb)
  have hW_La_old : pathWStar A_pts U La = if pa ∈ U' then 0 else endPsi A_pts ∅ La := by
    by_cases hpa : pa ∈ U'
    · simp only [hpa, ↓reduceIte]
      exact pathWStar_of_both_mem_U A_pts U hLa2 hLa_ne (hLa_hd ▸ hpa_iff.mp hpa) (hLa_lt ▸ ha)
    · simp only [hpa, ↓reduceIte]
      exact pathWStar_of_head_notMem_last_mem A_pts U hLa2 hLa_ne
        (hLa_hd ▸ fun h => hpa (hpa_iff.mpr h)) (hLa_lt ▸ ha)
  have hW_Lb_old : pathWStar A_pts U Lb = if pb ∈ U' then 0 else endPsi A_pts ∅ Lb.reverse := by
    by_cases hpb : pb ∈ U'
    · simp only [hpb, ↓reduceIte]
      exact pathWStar_of_both_mem_U A_pts U hLb2 hLb_ne (hLb_hd ▸ hb) (hLb_lt ▸ hpb_iff.mp hpb)
    · simp only [hpb, ↓reduceIte]
      exact pathWStar_of_head_mem_last_notMem A_pts U hLb2 hLb_ne
        (hLb_hd ▸ hb) (hLb_lt ▸ fun h => hpb (hpb_iff.mpr h))
  have hW_Pab_strong :
      pathWStar A_pts U' Pab ≤
        (if pa ∈ U' then 0 else endPsi A_pts ∅ (La ++ Lb)) +
        (if pb ∈ U' then 0 else endPsi A_pts ∅ (Lb.reverse ++ La.reverse)) := by
    have := pathWStar_append_le_strong A_pts U' hLa2 hLb2 hLa_ne hLb_ne
    simpa only [Pab, hLa_hd, hLb_lt] using this
  have hEnd_La_app : endPsi A_pts ∅ (La ++ Lb) ≤ endPsi A_pts ∅ La :=
    endPsi_empty_append_le A_pts hLa2 Lb
  have hEnd_Lb_app : endPsi A_pts ∅ (Lb.reverse ++ La.reverse) ≤ endPsi A_pts ∅ Lb.reverse :=
    endPsi_empty_append_le A_pts (by simpa using hLb2) La.reverse
  have hW_diff_le0 : pathWStar A_pts U' Pab ≤ pathWStar A_pts U La + pathWStar A_pts U Lb := by
    rw [hW_La_old, hW_Lb_old]
    split_ifs at hW_Pab_strong ⊢ <;> omega
  have hS_Pab0 : shortActInd U' Pab = 0 := by
    unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen (by omega)
  have hL5_La_ge0 : 0 ≤ long5ActInd U La := (long5ActInd_bounds U La).1
  have hL5_Lb_ge0 : 0 ≤ long5ActInd U Lb := (long5ActInd_bounds U Lb).1
  have hS_La_le1 : shortActInd U La ≤ 1 := (shortActInd_bounds U La).2
  have hS_Lb_le1 : shortActInd U Lb ≤ 1 := (shortActInd_bounds U Lb).2
  have hL5_Pab_le1 : long5ActInd U' Pab ≤ 1 := (long5ActInd_bounds U' Pab).2
  have hTriple_le2 : shortActInd U La + shortActInd U Lb + long5ActInd U' Pab ≤ 2 := by
    by_cases hLa_len2 : La.length = 2 <;> by_cases hLb_len2 : Lb.length = 2
    · have hPab_len4 : Pab.length = 4 := by dsimp [Pab]; rw [List.length_append]; omega
      have hL5_0 : long5ActInd U' Pab = 0 := by
        unfold long5ActInd; exact ite_eq_right_iff.mpr fun ⟨h5, _⟩ => absurd h5 (by omega)
      omega
    · have hS_Lb0 : shortActInd U Lb = 0 := by
        unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen hLb_len2
      omega
    · have hS_La0 : shortActInd U La = 0 := by
        unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen hLa_len2
      omega
    · have hS_La0 : shortActInd U La = 0 := by
        unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen hLa_len2
      omega
  have hPartUpd : ∀ x (hx' : x ∈ U'),
      partnerOf pc' hEnd' x hx' =
        if x = pa then pb
        else if x = pb then pa
        else partnerOf pc hEnd x (erase_subset _ _ (erase_subset _ _ hx')) := by
    intro x hx'
    have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
    by_cases hxa_p : x = pa
    · have hx_in_Pab : x ∈ Pab := hxa_p ▸ hPab_hd ▸ List.head_mem hPab_ne
      obtain ⟨_, _, hspec'⟩ := partnerOf_spec pc' hEnd' hx' List.mem_cons_self hx_in_Pab
      rw [hspec']; dsimp [otherEnd]; simp [hPab_hd, hPab_lt, hxa_p]
    · by_cases hxb_p : x = pb
      · have hx_in_Pab : x ∈ Pab := hxb_p ▸ hPab_lt ▸ List.getLast_mem hPab_ne
        obtain ⟨_, _, hspec'⟩ := partnerOf_spec pc' hEnd' hx' List.mem_cons_self hx_in_Pab
        rw [hspec']; dsimp [otherEnd]; simp [hPab_hd, hxb_p, hpa_ne_pb.symm]
      · simp only [hxa_p, hxb_p, ↓reduceIte]
        obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := hEnd.1 x hxU
        have hx_mem : x ∈ Px := hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
        have hPx_ne_Pa : Px ≠ Pa := fun h => hxa_p ((hU'_char x hx').1 (h ▸ hx_mem))
        have hPx_ne_Pb : Px ≠ Pb := fun h => hxb_p ((hU'_char x hx').2 (h ▸ hx_mem))
        have hPx_rest : Px ∈ pc'.paths :=
          List.mem_cons_of_mem Pab ((h2_mem Px).mpr ⟨(h1_mem Px).mpr ⟨hPx_in, hPx_ne_Pa⟩, hPx_ne_Pb⟩)
        obtain ⟨_, _, hspec_old⟩ := partnerOf_spec pc hEnd hxU hPx_in hx_mem
        obtain ⟨_, _, hspec_new⟩ := partnerOf_spec pc' hEnd' hx' hPx_rest hx_mem
        rw [hspec_new, hspec_old]
  dsimp only [U'] at hDeltaE hDeltaPhi hW_diff_le0 hS_Pab0 hL5_Pab_le1 hTriple_le2
  refine ⟨pc', hEnd', ?_, ?_, ?_, hPartUpd, ?_, by omega, ?_, ?_⟩
  · intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRr
    · omega
    · exact hGe2 P' (hRestProps P' hRr).1
  · intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRr
    · exact Or.inr hPab4
    · obtain ⟨h1, h2, h3, _⟩ := hRestProps P' hRr
      exact Or.inl ⟨h1, h2, h3⟩
  · intro P' hP' hbad'
    rcases List.mem_cons.mp hP' with rfl | hRr
    · exact absurd hbad'.1 (by omega)
    · obtain ⟨h1, h2, h3, _, _, hbad_iff⟩ := hRestProps P' hRr
      exact ⟨h1, h2, h3, hbad_iff.mp hbad'⟩
  · -- goodToFreeze preservation on untouched paths
    intro x hx' hx_ne_pa hx_ne_pb hpx_ne_a hpx_ne_b hgood
    let hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
    obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := hEnd.1 x hxU
    have hx_mem : x ∈ Px := hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
    have hPx_ne_Pa : Px ≠ Pa := fun h => hx_ne_pa ((hU'_char x hx').1 (h ▸ hx_mem))
    have hPx_ne_Pb : Px ≠ Pb := fun h => hx_ne_pb ((hU'_char x hx').2 (h ▸ hx_mem))
    have hPx_in' : Px ∈ pc'.paths :=
      List.mem_cons_of_mem Pab ((h2_mem Px).mpr ⟨(h1_mem Px).mpr ⟨hPx_in, hPx_ne_Pa⟩, hPx_ne_Pb⟩)
    have hPartEq : partnerOf pc' hEnd' x hx' = partnerOf pc hEnd x hxU := by
      rw [hPartUpd x hx']
      have h1 : x ≠ pa := hx_ne_pa
      have h2 : x ≠ pb := hx_ne_pb
      simp only [h1, h2, ↓reduceIte]
    have hPx_r_ne : Px.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPx_ne
    have hPathEq : pathFrom pc' hEnd' x hx' = pathFrom pc hEnd x hxU := by
      obtain ⟨hor', hcost', _, _, hends'⟩ := pathFrom_spec pc' hEnd' hx' hPx_in' hx_mem
      obtain ⟨hor, hcost, _, _, hends⟩ := pathFrom_spec pc hEnd hxU hPx_in hx_mem
      have hhd' := (hends' hcost'.1).1
      have hhd := (hends hcost.1).1
      have hne_ends := head_ne_getLast_of_nodup_ge_two hPx_ne (pc.all_costOne Px hPx_in).2.1 (hGe2 Px hPx_in)
      rcases hor' with h1 | h1 <;> rcases hor with h2 | h2
      · exact h1.trans h2.symm
      · exfalso
        have e1 : Px.head hPx_ne = x := by simpa [h1] using hhd'
        have e2 : Px.getLast hPx_ne = x := by
          have := List.head_reverse hPx_r_ne; simpa [h2, this] using hhd
        exact hne_ends (e1.trans e2.symm)
      · exfalso
        have e1 : Px.getLast hPx_ne = x := by
          have := List.head_reverse hPx_r_ne; simpa [h1, this] using hhd'
        have e2 : Px.head hPx_ne = x := by simpa [h2] using hhd
        exact hne_ends (e2.trans e1.symm)
      · exact h1.trans h2.symm
    have hp_iff : partnerOf pc hEnd x hxU ∈ U' ↔ partnerOf pc hEnd x hxU ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨hpx_ne_b, hpx_ne_a, h⟩⟩
    dsimp [goodToFreeze] at hgood ⊢
    rw [hPathEq, hPartEq]
    rcases hgood with h1 | ⟨h1, h2⟩ | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨fun h => h1 (hp_iff.mp h), h2⟩)
    · exact Or.inr (Or.inr h3)
  · -- Phi_chain ≤ Phi_chain - 1
    dsimp [pathPhiWeight] at hDeltaPhi
    rw [hS_Pab0] at hDeltaPhi
    omega
  · -- When pa ∉ U: Phi_chain ≤ Phi_chain - 2, and ≤ -3 when La = [pa, m, a] non-A_pts!
    intro hpa_notU
    change pa ∉ U at hpa_notU
    have hpa_notU' : pa ∉ U' := fun h => hpa_notU (hpa_iff.mp h)
    have hS_La0 : shortActInd U La = 0 := by
      unfold shortActInd
      exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hLa_hd ▸ (hall hLa_ne).1) hpa_notU
    have hL5_Pab0 : long5ActInd ((U.erase a).erase b) Pab = 0 := by
      unfold long5ActInd
      exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ => absurd (hPab_hd ▸ (hall hPab_ne).1) hpa_notU'
    dsimp [pathPhiWeight] at hDeltaPhi
    rw [hS_Pab0, hS_La0, hL5_Pab0] at hDeltaPhi
    refine ⟨by omega, ?_⟩
    rintro ⟨m, hpaA, hmA, haA, hFa_eq⟩
    change pa ∉ A_pts at hpaA
    have hLa_eq : La = [pa, m, a] := by
      dsimp [La]; rw [hFa_eq]; rfl
    have hEnd_La0 : endPsi A_pts ∅ La = 0 := by
      rw [hLa_eq]; dsimp [endPsi]; simp [hpaA, hmA]
    have hEnd_LaLb_neg1 : endPsi A_pts ∅ (La ++ Lb) = -1 := by
      rcases hLb_def : Lb with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · simp [hLb_def] at hLb2
      · simp [hLb_def] at hLb2
      · rw [hLa_eq]; dsimp [endPsi]; simp [hpaA, hmA, haA]
    have hW_diff_neg1 :
        pathWStar A_pts ((U.erase a).erase b) Pab ≤ pathWStar A_pts U La + pathWStar A_pts U Lb - 1 := by
      change pathWStar A_pts U' Pab ≤ _
      rw [hW_La_old, hW_Lb_old]
      simp only [hpa_notU', ↓reduceIte, hEnd_La0, hEnd_LaLb_neg1] at hW_Pab_strong ⊢
      by_cases hpb : pb ∈ U' <;> simp only [hpb, ↓reduceIte] at hW_Pab_strong ⊢ <;> omega
    omega

/-!
## Primitives 3 & 4: `op_rotate_closed_pair` and `op_absorb_head_onto`
-/

private lemma isCostOnePath_tail_of_cons {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {x y : Fin N} {tl : List (Fin N)} (h : IsCostOnePath c (x :: y :: tl)) :
    IsCostOnePath c (y :: tl) :=
  ⟨List.cons_ne_nil y tl, (List.nodup_cons.mp h.2.1).2,
    fun e he => h.2.2 e (List.mem_cons_of_mem (s(x, y)) he)⟩

private lemma isCostOnePath_singleton {N : ℕ} (c : Sym2 (Fin N) → ℝ) (x : Fin N) :
    IsCostOnePath c [x] :=
  ⟨List.cons_ne_nil x [], List.nodup_singleton x, by simp [openChainEdges]⟩

theorem op_rotate_closed_pair {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (hpart : partnerOf pc hEnd u hu = v)
    (h3 : 3 ≤ (pathFrom pc hEnd u hu).length)
    (hEdge1 : c s(u, v) = 1)
    (hNotGood : ¬goodToFreeze A_pts pc hEnd u hu) :
    ∃ (pc' : PathCover c S), IsEndpointSet pc' ((U.erase u).erase v) ∧
      (∀ P' ∈ pc'.paths, 2 ≤ P'.length) ∧
      (∀ P' ∈ pc'.paths,
        (P' ∈ pc.paths ∧ u ∉ P' ∧ v ∉ P') ∨
        (3 ≤ P'.length ∧ ∀ z ∈ P', z ∉ (U.erase u).erase v)) ∧
      (∀ P' ∈ pc'.paths, IsBadHalfShort A_pts ((U.erase u).erase v) P' →
        P' ∈ pc.paths ∧ u ∉ P' ∧ v ∉ P' ∧ IsBadHalfShort A_pts U P') ∧
      E_star A_pts pc' ((U.erase u).erase v) ≤ E_star A_pts pc U ∧
      Phi_chain A_pts pc' ((U.erase u).erase v) ≤ Phi_chain A_pts pc U := by
  let U' := (U.erase u).erase v
  have huv_ne : u ≠ v := fun h => partnerOf_ne_self pc hGe2 hEnd hu (hpart.trans h.symm)
  obtain ⟨_, n1, tl, hLu_def, hn1A, hRem2⟩ :=
    not_goodToFreeze_ge_three_iff A_pts pc hEnd hu h3 hNotGood
  obtain ⟨Pu, hPu_in, hPu_ne, hu_end⟩ := hEnd.1 u hu
  have huPu : u ∈ Pu := hu_end.elim (fun h => h ▸ List.head_mem hPu_ne) (fun h => h ▸ List.getLast_mem hPu_ne)
  have hvPu : v ∈ Pu := hpart ▸ partnerOf_mem_path pc hEnd hu hPu_in huPu
  obtain ⟨hLu_or, hLu_cost, hLu_fs, hLu_len, hLu_ends⟩ := pathFrom_spec pc hEnd hu hPu_in huPu
  have hLu_cost' : IsCostOnePath c (u :: n1 :: tl) := hLu_def ▸ hLu_cost
  have hRem_cost : IsCostOnePath c (n1 :: tl) := isCostOnePath_tail_of_cons hLu_cost'
  have hRem_ne : n1 :: tl ≠ [] := List.cons_ne_nil n1 tl
  have hRem_lt : (n1 :: tl).getLast hRem_ne = v := by
    have h1 := (hLu_ends hLu_cost.1).2.trans hpart
    have h2 : (u :: n1 :: tl).getLast (List.cons_ne_nil u (n1 :: tl)) = (n1 :: tl).getLast hRem_ne :=
      List.getLast_cons hRem_ne
    have h3' : (u :: n1 :: tl).getLast (List.cons_ne_nil u (n1 :: tl)) = v := by
      simpa [hLu_def] using h1
    exact h2.symm.trans h3'
  have hu_not_rem : u ∉ n1 :: tl := (List.nodup_cons.mp hLu_cost'.2.1).1
  have hDisjRemU : Disjoint (n1 :: tl).toFinset ([u] : List (Fin N)).toFinset := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    rw [List.mem_toFinset] at hz1 hz2
    rw [List.mem_singleton.mp hz2] at hz1
    exact hu_not_rem hz1
  have hProt_cost : IsCostOnePath c ((n1 :: tl) ++ [u]) :=
    hRem_cost.append (isCostOnePath_singleton c u) hDisjRemU
      (by rw [hRem_lt]; simp [Sym2.eq_swap, hEdge1])
  let Prot := (n1 :: tl) ++ [u]
  have hProt_ne : Prot ≠ [] := hProt_cost.1
  have hProt3 : 3 ≤ Prot.length := by
    have : 2 ≤ (n1 :: tl).length := hRem2
    change 3 ≤ ((n1 :: tl) ++ [u]).length
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega
  have hProt_hd : Prot.head hProt_ne = n1 := head_append_left (n1 :: tl) [u] hRem_ne
  have hProt_lt : Prot.getLast hProt_ne = u :=
    getLast_append_right (n1 :: tl) [u] (List.cons_ne_nil u [])
  have hProt_fs : Prot.toFinset = Pu.toFinset := by
    rw [← hLu_fs, hLu_def]
    dsimp [Prot]
    ext z
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
        (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) Or.inl),
      fun h => h.elim (fun h1 => Or.inr (Or.inr h1))
        (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inl h3)))⟩
  obtain ⟨_, h1_len, h1_mem, h1_pw, h1_disj, h1_un, h1_sum⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hPu_in
  let rest := pc.paths.erase Pu
  have hDisjProtRest : ∀ R ∈ rest, Disjoint Prot.toFinset R.toFinset :=
    fun R hR => hProt_fs ▸ h1_disj R hR
  let pc' : PathCover c S :=
    { paths := Prot :: rest
      all_costOne := fun R hR => by
        rcases List.mem_cons.mp hR with rfl | hRr
        · exact hProt_cost
        · exact pc.all_costOne R ((h1_mem R).mp hRr).1
      pairwise_disj := List.pairwise_cons.mpr ⟨hDisjProtRest, h1_pw⟩
      union_eq := by
        simp only [pathListUnion, hProt_fs]
        rw [← pc.union_eq, h1_un] }
  have hNoU'_in_Pu : ∀ z ∈ Pu, z ∉ U' := by
    intro z hzPu hzU'
    have hzv : z ≠ v := (mem_erase.mp hzU').1
    have hzu : z ≠ u := (mem_erase.mp (mem_erase.mp hzU').2).1
    have hzU : z ∈ U := erase_subset _ _ (erase_subset _ _ hzU')
    obtain ⟨_, hz_end⟩ := hEnd.2 z hzU Pu hPu_in hzPu
    obtain ⟨_, _, hpart_u⟩ := partnerOf_spec pc hEnd hu hPu_in huPu
    have hv_eq : v = otherEnd Pu hPu_ne u := hpart.symm.trans hpart_u
    dsimp [otherEnd] at hv_eq
    rcases hu_end with h1 | h1 <;> rcases hz_end with h2 | h2
    · exact hzu (h2.trans h1.symm)
    · simp only [h1, ↓reduceIte] at hv_eq
      exact hzv (h2.trans hv_eq.symm)
    · have hnot : u ≠ Pu.head hPu_ne := fun h => huv_ne (h.trans (by
        have := head_ne_getLast_of_nodup_ge_two hPu_ne (pc.all_costOne Pu hPu_in).2.1 (hGe2 Pu hPu_in)
        exact absurd (h.symm.trans h1) this))
      simp only [hnot, ↓reduceIte] at hv_eq
      exact hzv (h2.trans hv_eq.symm)
    · exact hzu (h2.trans h1.symm)
  have hNoU'_in_Prot : ∀ z ∈ Prot, z ∉ U' := fun z hz =>
    hNoU'_in_Pu z (List.mem_toFinset.mp (hProt_fs ▸ List.mem_toFinset.mpr hz))
  have hEnd' : IsEndpointSet pc' U' := by
    constructor
    · intro x hx'
      have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
      obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := hEnd.1 x hxU
      have hx_mem : x ∈ Px := hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
      have hPx_ne_Pu : Px ≠ Pu := fun h => hNoU'_in_Pu x (h ▸ hx_mem) hx'
      exact ⟨Px, List.mem_cons_of_mem Prot ((h1_mem Px).mpr ⟨hPx_in, hPx_ne_Pu⟩), hPx_ne, hx_end⟩
    · intro x hx' R hR hxR
      have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
      rcases List.mem_cons.mp hR with rfl | hRr
      · exact absurd hx' (hNoU'_in_Prot x hxR)
      · exact hEnd.2 x hxU R ((h1_mem R).mp hRr).1 hxR
  have hRestProps : ∀ R ∈ rest,
      R ∈ pc.paths ∧ u ∉ R ∧ v ∉ R ∧
      pathWStar A_pts U' R = pathWStar A_pts U R ∧
      pathPhiWeight A_pts U' R = pathPhiWeight A_pts U R ∧
      (IsBadHalfShort A_pts U' R ↔ IsBadHalfShort A_pts U R) := by
    intro R hR
    have hR_in : R ∈ pc.paths := ((h1_mem R).mp hR).1
    have hR_ne : R ≠ [] := (pc.all_costOne R hR_in).1
    have hu_not_R : u ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R hR) (List.mem_toFinset.mpr huPu) (List.mem_toFinset.mpr h)
    have hv_not_R : v ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R hR) (List.mem_toFinset.mpr hvPu) (List.mem_toFinset.mpr h)
    have hhd_iff : R.head hR_ne ∈ U' ↔ R.head hR_ne ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨fun hEq => hv_not_R (hEq ▸ List.head_mem hR_ne),
        fun hEq => hu_not_R (hEq ▸ List.head_mem hR_ne), h⟩⟩
    have hlt_iff : R.getLast hR_ne ∈ U' ↔ R.getLast hR_ne ∈ U := by
      dsimp [U']; simp only [mem_erase]
      exact ⟨fun h => h.2.2, fun h => ⟨fun hEq => hv_not_R (hEq ▸ List.getLast_mem hR_ne),
        fun hEq => hu_not_R (hEq ▸ List.getLast_mem hR_ne), h⟩⟩
    obtain ⟨hw, _, _, hphi, hbad⟩ :=
      untouched_path_invariants A_pts U' U (hGe2 R hR_in) hR_ne hhd_iff hlt_iff
    exact ⟨hR_in, hu_not_R, hv_not_R, hw, hphi, hbad⟩
  have hCardU' : U'.card + 2 = U.card := by
    have hv_er : v ∈ U.erase u := mem_erase.mpr ⟨huv_ne.symm, hv⟩
    have c1 := Finset.card_erase_add_one hv_er
    have c2 := Finset.card_erase_add_one hu
    dsimp [U']; omega
  have hLenPaths : pc'.paths.length = pc.paths.length := by
    change (Prot :: rest).length = pc.paths.length
    simp only [List.length_cons]; dsimp [rest]; omega
  have hW_Pu_old : pathWStar A_pts U Pu = 0 := by
    have hW_eq : pathWStar A_pts U Pu = pathWStar A_pts U (pathFrom pc hEnd u hu) := by
      rcases hLu_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathWStar_reverse]]
    rw [hW_eq]
    have hhd_in : (pathFrom pc hEnd u hu).head hLu_cost.1 ∈ U := by
      rw [(hLu_ends hLu_cost.1).1]; exact hu
    have hlt_in : (pathFrom pc hEnd u hu).getLast hLu_cost.1 ∈ U := by
      rw [(hLu_ends hLu_cost.1).2, hpart]; exact hv
    exact pathWStar_of_both_mem_U A_pts U (by omega) hLu_cost.1 hhd_in hlt_in
  have hW_Prot_new : pathWStar A_pts U' Prot = -6 :=
    pathWStar_eq_neg_six A_pts U' (by omega) hProt_ne
      (hNoU'_in_Prot _ (List.head_mem hProt_ne))
      (hNoU'_in_Prot _ (List.getLast_mem hProt_ne))
      (Or.inl (hProt_hd ▸ hn1A))
  have hS_Pu_old : shortActInd U Pu = 0 := by
    have hPu3 : 3 ≤ Pu.length := hLu_len ▸ h3
    unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen (by omega)
  have hS_Prot_new : shortActInd U' Prot = 0 := by
    unfold shortActInd; exact ite_eq_right_iff.mpr fun ⟨hlen, _⟩ => absurd hlen (by omega)
  have hL5_Prot_new : long5ActInd U' Prot = 0 := by
    unfold long5ActInd
    exact ite_eq_right_iff.mpr fun ⟨_, hall⟩ =>
      absurd (hall hProt_ne).1 (hNoU'_in_Prot _ (List.head_mem hProt_ne))
  have hL5_Pu_ge0 : 0 ≤ long5ActInd U Pu := (long5ActInd_bounds U Pu).1
  refine ⟨pc', hEnd', ?_, ?_, ?_, ?_, ?_⟩
  · intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRr
    · omega
    · exact hGe2 P' (hRestProps P' hRr).1
  · intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRr
    · exact Or.inr ⟨hProt3, hNoU'_in_Prot⟩
    · obtain ⟨h1, h2, h3', _⟩ := hRestProps P' hRr
      exact Or.inl ⟨h1, h2, h3'⟩
  · intro P' hP' hbad'
    rcases List.mem_cons.mp hP' with rfl | hRr
    · exact absurd hbad'.1 (by omega)
    · obtain ⟨h1, h2, h3', _, _, hbad_iff⟩ := hRestProps P' hRr
      exact ⟨h1, h2, h3', hbad_iff.mp hbad'⟩
  · change 9 * ((Prot :: rest).length : ℤ) + ((Prot :: rest).map (pathWStar A_pts U')).sum - 3 * (U'.card : ℤ) ≤
      9 * (pc.paths.length : ℤ) + (pc.paths.map (pathWStar A_pts U)).sum - 3 * (U.card : ℤ)
    have hLP : (Prot :: rest).length = pc.paths.length := hLenPaths
    rw [hLP, h1_sum (pathWStar A_pts U)]
    simp only [List.map_cons, List.sum_cons]
    change 9 * (pc.paths.length : ℤ) + (pathWStar A_pts U' Prot + (rest.map (pathWStar A_pts U')).sum) -
        3 * (U'.card : ℤ) ≤
      9 * (pc.paths.length : ℤ) + (pathWStar A_pts U Pu + (rest.map (pathWStar A_pts U)).sum) -
        3 * (U.card : ℤ)
    rw [List.map_congr_left (fun R hR => (hRestProps R hR).2.2.2.1), hW_Prot_new, hW_Pu_old]
    omega
  · change 9 * ((Prot :: rest).length : ℤ) + ((Prot :: rest).map (pathPhiWeight A_pts U')).sum - 3 * (U'.card : ℤ) ≤
      9 * (pc.paths.length : ℤ) + (pc.paths.map (pathPhiWeight A_pts U)).sum - 3 * (U.card : ℤ)
    have hLP : (Prot :: rest).length = pc.paths.length := hLenPaths
    rw [hLP, h1_sum (pathPhiWeight A_pts U)]
    simp only [List.map_cons, List.sum_cons]
    change 9 * (pc.paths.length : ℤ) + (pathPhiWeight A_pts U' Prot + (rest.map (pathPhiWeight A_pts U')).sum) -
        3 * (U'.card : ℤ) ≤
      9 * (pc.paths.length : ℤ) + (pathPhiWeight A_pts U Pu + (rest.map (pathPhiWeight A_pts U)).sum) -
        3 * (U.card : ℤ)
    rw [List.map_congr_left (fun R hR => (hRestProps R hR).2.2.2.2.1)]
    have hPhi_Prot : pathPhiWeight A_pts U' Prot = -6 := by
      dsimp [pathPhiWeight]; rw [hW_Prot_new, hS_Prot_new, hL5_Prot_new]; norm_num
    have hPhi_Pu : 0 ≤ pathPhiWeight A_pts U Pu := by
      dsimp [pathPhiWeight]; rw [hW_Pu_old, hS_Pu_old]; omega
    rw [hPhi_Prot]
    omega

theorem op_absorb_head_onto {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {v₀ v₁ : Fin N} (hv₀ : v₀ ∈ U) (hv₁ : v₁ ∈ U) (h01_ne : v₀ ≠ v₁)
    (hNotSame : partnerOf pc hEnd v₀ hv₀ ≠ v₁)
    (hEdge01 : c s(v₀, v₁) = 1)
    (h3_1 : 3 ≤ (pathFrom pc hEnd v₁ hv₁).length)
    (hNotGood1 : ¬goodToFreeze A_pts pc hEnd v₁ hv₁) :
    ∃ (pc₁ : PathCover c S) (hEnd₁ : IsEndpointSet pc₁ (U.erase v₀)),
      (∀ P' ∈ pc₁.paths, 2 ≤ P'.length) ∧
      (∀ P' ∈ pc₁.paths, ∀ hP' : P' ≠ [],
        P'.length = 2 → P'.head hP' ∈ U.erase v₀ → P'.getLast hP' ∈ U.erase v₀ →
        P' ∈ pc.paths ∧ P'.head hP' ∈ U ∧ P'.getLast hP' ∈ U) ∧
      (∀ P' ∈ pc₁.paths, IsBadHalfShort A_pts (U.erase v₀) P' →
        P' ∈ pc.paths ∧ v₀ ∉ P' ∧ v₁ ∉ P' ∧ IsBadHalfShort A_pts U P') ∧
      partnerOf pc₁ hEnd₁ v₁ (mem_erase.mpr ⟨h01_ne.symm, hv₁⟩) = partnerOf pc hEnd v₀ hv₀ ∧
      E_star A_pts pc₁ (U.erase v₀) ≤ E_star A_pts pc U := by
  let U₁ := U.erase v₀
  obtain ⟨_, n1, tl, hL1_def, hn1A, hRem2⟩ :=
    not_goodToFreeze_ge_three_iff A_pts pc hEnd hv₁ h3_1 hNotGood1
  obtain ⟨P₀, hP₀_in, hP₀_ne, hv₀_end⟩ := hEnd.1 v₀ hv₀
  obtain ⟨P₁, hP₁_in, hP₁_ne, hv₁_end⟩ := hEnd.1 v₁ hv₁
  have hv₀_mem : v₀ ∈ P₀ := hv₀_end.elim (fun h => h ▸ List.head_mem hP₀_ne) (fun h => h ▸ List.getLast_mem hP₀_ne)
  have hv₁_mem : v₁ ∈ P₁ := hv₁_end.elim (fun h => h ▸ List.head_mem hP₁_ne) (fun h => h ▸ List.getLast_mem hP₁_ne)
  have hP₀_ne_P₁ : P₀ ≠ P₁ := by
    intro hEq
    subst hEq
    obtain ⟨_, hv₁_end₀⟩ := hEnd.2 v₁ hv₁ P₀ hP₀_in hv₁_mem
    obtain ⟨_, _, hpart₀⟩ := partnerOf_spec pc hEnd hv₀ hP₀_in hv₀_mem
    apply hNotSame
    rw [hpart₀]; dsimp [otherEnd]
    rcases hv₀_end with h1 | h1 <;> rcases hv₁_end₀ with h2 | h2
    · exact absurd (h1.trans h2.symm) h01_ne
    · simp [h1, h2]
    · have hnot : v₀ ≠ P₀.head hP₀_ne := fun h => h01_ne (h.trans h2.symm)
      simp [hnot, h2]
    · exact absurd (h1.trans h2.symm) h01_ne
  obtain ⟨hF₀_or, hF₀_cost, hF₀_fs, hF₀_len, hF₀_ends⟩ := pathFrom_spec pc hEnd hv₀ hP₀_in hv₀_mem
  obtain ⟨hF₁_or, hF₁_cost, hF₁_fs, _, hF₁_ends⟩ := pathFrom_spec pc hEnd hv₁ hP₁_in hv₁_mem
  let L₀ := (pathFrom pc hEnd v₀ hv₀).reverse
  let p₀ := partnerOf pc hEnd v₀ hv₀
  let p₁ := partnerOf pc hEnd v₁ hv₁
  have hL₀_cost : IsCostOnePath c L₀ := hF₀_cost.reverse
  have hL₀_ne : L₀ ≠ [] := hL₀_cost.1
  have hL₀2 : 2 ≤ L₀.length := by
    dsimp [L₀]; rw [List.length_reverse, hF₀_len]; exact hGe2 P₀ hP₀_in
  have hL₀_fs : L₀.toFinset = P₀.toFinset := by
    dsimp [L₀]; rw [List.toFinset_reverse, hF₀_fs]
  have hL₀_hd : L₀.head hL₀_ne = p₀ := by
    dsimp [L₀]; rw [List.head_reverse hL₀_ne]; exact (hF₀_ends hF₀_cost.1).2
  have hL₀_lt : L₀.getLast hL₀_ne = v₀ := by
    dsimp [L₀]; rw [List.getLast_reverse hL₀_ne]; exact (hF₀_ends hF₀_cost.1).1
  have hL₁_cost' : IsCostOnePath c (v₁ :: n1 :: tl) := hL1_def ▸ hF₁_cost
  let P₁' := n1 :: tl
  have hP₁'_cost : IsCostOnePath c P₁' := isCostOnePath_tail_of_cons hL₁_cost'
  have hP₁'_ne : P₁' ≠ [] := List.cons_ne_nil n1 tl
  have hP₁'_hd : P₁'.head hP₁'_ne = n1 := rfl
  have hP₁'_lt : P₁'.getLast hP₁'_ne = p₁ := by
    have h1 := (hF₁_ends hF₁_cost.1).2
    have h2 : (v₁ :: n1 :: tl).getLast (List.cons_ne_nil v₁ (n1 :: tl)) = P₁'.getLast hP₁'_ne :=
      List.getLast_cons hP₁'_ne
    have h3' : (v₁ :: n1 :: tl).getLast (List.cons_ne_nil v₁ (n1 :: tl)) = p₁ := by
      simpa [hL1_def] using h1
    exact h2.symm.trans h3'
  obtain ⟨h1_nd, h1_len, h1_mem, h1_pw, h1_disj, h1_un, h1_sum⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hP₀_in
  have hP₁_er1 : P₁ ∈ pc.paths.erase P₀ := (h1_mem P₁).mpr ⟨hP₁_in, hP₀_ne_P₁.symm⟩
  obtain ⟨_, h2_len, h2_mem, h2_pw, h2_disj, h2_un, h2_sum⟩ :=
    erase_nodup_props (pc.paths.erase P₀) h1_nd h1_pw hP₁_er1
  have hDisjP₀P₁ : Disjoint P₀.toFinset P₁.toFinset := h1_disj P₁ hP₁_er1
  have hv₁_not_L₀ : v₁ ∉ L₀ := fun h =>
    Finset.disjoint_left.mp hDisjP₀P₁ (hL₀_fs ▸ List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hv₁_mem)
  have hDisjL₀v₁ : Disjoint L₀.toFinset ([v₁] : List (Fin N)).toFinset := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    rw [List.mem_toFinset] at hz1 hz2
    rw [List.mem_singleton.mp hz2] at hz1
    exact hv₁_not_L₀ hz1
  have hP₀'_cost : IsCostOnePath c (L₀ ++ [v₁]) :=
    hL₀_cost.append (isCostOnePath_singleton c v₁) hDisjL₀v₁
      (by rw [hL₀_lt]; simpa using hEdge01)
  let P₀' := L₀ ++ [v₁]
  have hP₀'_ne : P₀' ≠ [] := hP₀'_cost.1
  have hP₀'3 : 3 ≤ P₀'.length := by
    have : 2 ≤ L₀.length := hL₀2
    change 3 ≤ (L₀ ++ [v₁]).length
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hP₀'_hd : P₀'.head hP₀'_ne = p₀ := (head_append_left L₀ [v₁] hL₀_ne).trans hL₀_hd
  have hP₀'_lt : P₀'.getLast hP₀'_ne = v₁ :=
    getLast_append_right L₀ [v₁] (List.cons_ne_nil v₁ [])
  have hv₁_not_P₁' : v₁ ∉ P₁' := (List.nodup_cons.mp hL₁_cost'.2.1).1
  have hP₁_fs_eq : P₁.toFinset = insert v₁ P₁'.toFinset := by
    rw [← hF₁_fs, hL1_def]
    ext z; simp only [P₁', List.mem_toFinset, List.mem_cons, mem_insert]
  have hP₀'_fs : P₀'.toFinset = insert v₁ P₀.toFinset := by
    ext z
    simp only [P₀', mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
    have hzP₀ : z ∈ L₀ ↔ z ∈ P₀ := by rw [← List.mem_toFinset, hL₀_fs, List.mem_toFinset]
    rw [hzP₀, or_comm]
  have hDisj01' : Disjoint P₀'.toFinset P₁'.toFinset := by
    rw [hP₀'_fs, Finset.disjoint_insert_left]
    refine ⟨hv₁_not_P₁' |> fun h hn => h (List.mem_toFinset.mp hn), ?_⟩
    exact Finset.disjoint_of_subset_right
      (show P₁'.toFinset ⊆ P₁.toFinset by rw [hP₁_fs_eq]; exact subset_insert _ _) hDisjP₀P₁
  have hUnion01' : P₀'.toFinset ∪ P₁'.toFinset = P₀.toFinset ∪ P₁.toFinset := by
    rw [hP₀'_fs, hP₁_fs_eq]
    ext z; simp only [mem_union, mem_insert]
    exact ⟨fun h => h.elim (fun h0 => h0.elim (fun hv => Or.inr (Or.inl hv)) Or.inl)
        (fun h1 => Or.inr (Or.inr h1)),
      fun h => h.elim (fun h0 => Or.inl (Or.inr h0))
        (fun h1 => h1.elim (fun hv => Or.inl (Or.inl hv)) Or.inr)⟩
  let rest := (pc.paths.erase P₀).erase P₁
  have hDisj0Rest : ∀ R ∈ rest, Disjoint P₀'.toFinset R.toFinset := by
    intro R hR
    refine Finset.disjoint_of_subset_left
      (show P₀'.toFinset ⊆ P₀.toFinset ∪ P₁.toFinset by rw [← hUnion01']; exact subset_union_left) ?_
    rw [Finset.disjoint_union_left]
    exact ⟨h1_disj R ((h2_mem R).mp hR).1, h2_disj R hR⟩
  have hDisj1Rest : ∀ R ∈ rest, Disjoint P₁'.toFinset R.toFinset := by
    intro R hR
    refine Finset.disjoint_of_subset_left
      (show P₁'.toFinset ⊆ P₀.toFinset ∪ P₁.toFinset by rw [← hUnion01']; exact subset_union_right) ?_
    rw [Finset.disjoint_union_left]
    exact ⟨h1_disj R ((h2_mem R).mp hR).1, h2_disj R hR⟩
  let pc₁ : PathCover c S :=
    { paths := P₀' :: P₁' :: rest
      all_costOne := fun R hR => by
        rcases List.mem_cons.mp hR with rfl | hR1
        · exact hP₀'_cost
        · rcases List.mem_cons.mp hR1 with rfl | hRr
          · exact hP₁'_cost
          · exact pc.all_costOne R ((h1_mem R).mp ((h2_mem R).mp hRr).1).1
      pairwise_disj := List.pairwise_cons.mpr
        ⟨fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hRr
          · exact hDisj01'
          · exact hDisj0Rest R hRr,
         List.pairwise_cons.mpr ⟨hDisj1Rest, h2_pw⟩⟩
      union_eq := by
        simp only [pathListUnion]
        rw [← Finset.union_assoc, hUnion01']
        have hEqS : pathListUnion pc.paths = P₀.toFinset ∪ (P₁.toFinset ∪ pathListUnion rest) := by
          rw [h1_un, h2_un]
        rw [← pc.union_eq, hEqS, Finset.union_assoc] }
  -- Endpoint characterizations in P₀ and P₁
  have hP₀_U₁ : ∀ x ∈ U₁, x ∈ P₀ → x = p₀ := by
    intro x hx₁ hxP₀
    have hxv₀ : x ≠ v₀ := (mem_erase.mp hx₁).1
    have hxU : x ∈ U := (mem_erase.mp hx₁).2
    obtain ⟨_, hx_end⟩ := hEnd.2 x hxU P₀ hP₀_in hxP₀
    obtain ⟨_, _, hpart₀⟩ := partnerOf_spec pc hEnd hv₀ hP₀_in hv₀_mem
    dsimp [p₀]; rw [hpart₀]; dsimp [otherEnd]
    rcases hv₀_end with h1 | h1 <;> rcases hx_end with h2 | h2
    · exact absurd (h2.trans h1.symm) hxv₀
    · simp [h1, h2]
    · have hnot : v₀ ≠ P₀.head hP₀_ne := fun h => hxv₀ (h2.trans h.symm)
      simp [hnot, h2]
    · exact absurd (h2.trans h1.symm) hxv₀
  have hP₁_U : ∀ x ∈ U, x ∈ P₁ → x = v₁ ∨ x = p₁ := by
    intro x hxU hxP₁
    by_cases hxv₁ : x = v₁
    · exact Or.inl hxv₁
    · right
      obtain ⟨_, hx_end⟩ := hEnd.2 x hxU P₁ hP₁_in hxP₁
      obtain ⟨_, _, hpart₁⟩ := partnerOf_spec pc hEnd hv₁ hP₁_in hv₁_mem
      dsimp [p₁]; rw [hpart₁]; dsimp [otherEnd]
      rcases hv₁_end with h1 | h1 <;> rcases hx_end with h2 | h2
      · exact absurd (h2.trans h1.symm) hxv₁
      · simp [h1, h2]
      · have hnot : v₁ ≠ P₁.head hP₁_ne := fun h => hxv₁ (h2.trans h.symm)
        simp [hnot, h2]
      · exact absurd (h2.trans h1.symm) hxv₁
  have hn1_ne_p₁ : n1 ≠ p₁ := by
    have := head_ne_getLast_of_nodup_ge_two hP₁'_ne hP₁'_cost.2.1 hRem2
    rwa [hP₁'_hd, hP₁'_lt] at this
  have hn1_ne_v₁ : n1 ≠ v₁ := fun h => hv₁_not_P₁' (h ▸ List.mem_cons_self)
  have hn1_in_P₁ : n1 ∈ P₁ :=
    List.mem_toFinset.mp (hP₁_fs_eq ▸ mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self))
  have hn1_not_U : n1 ∉ U := fun h =>
    (hP₁_U n1 h hn1_in_P₁).elim hn1_ne_v₁ hn1_ne_p₁
  have hn1_not_U₁ : n1 ∉ U₁ := fun h => hn1_not_U (erase_subset _ _ h)
  have hEnd₁ : IsEndpointSet pc₁ U₁ := by
    constructor
    · intro x hx₁
      have hxU : x ∈ U := erase_subset _ _ hx₁
      obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := hEnd.1 x hxU
      have hx_mem : x ∈ Px := hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
      by_cases hxP₀ : Px = P₀
      · subst hxP₀
        exact ⟨P₀', List.mem_cons_self, hP₀'_ne, Or.inl ((hP₀_U₁ x hx₁ hx_mem).trans hP₀'_hd.symm)⟩
      · by_cases hxP₁ : Px = P₁
        · subst hxP₁
          rcases hP₁_U x hxU hx_mem with rfl | hxp₁
          · exact ⟨P₀', List.mem_cons_self, hP₀'_ne, Or.inr hP₀'_lt.symm⟩
          · exact ⟨P₁', List.mem_cons_of_mem P₀' List.mem_cons_self, hP₁'_ne, Or.inr (hxp₁.trans hP₁'_lt.symm)⟩
        · have hPx_rest : Px ∈ rest := (h2_mem Px).mpr ⟨(h1_mem Px).mpr ⟨hPx_in, hxP₀⟩, hxP₁⟩
          exact ⟨Px, List.mem_cons_of_mem P₀' (List.mem_cons_of_mem P₁' hPx_rest), hPx_ne, hx_end⟩
    · intro x hx₁ R hR hxR
      have hxU : x ∈ U := erase_subset _ _ hx₁
      rcases List.mem_cons.mp hR with rfl | hR1
      · have hx_fs : x ∈ insert v₁ P₀.toFinset := hP₀'_fs ▸ List.mem_toFinset.mpr hxR
        rcases mem_insert.mp hx_fs with rfl | hxP₀
        · exact ⟨hP₀'_ne, Or.inr hP₀'_lt.symm⟩
        · exact ⟨hP₀'_ne, Or.inl ((hP₀_U₁ x hx₁ (List.mem_toFinset.mp hxP₀)).trans hP₀'_hd.symm)⟩
      · rcases List.mem_cons.mp hR1 with rfl | hRr
        · have hxP₁ : x ∈ P₁ :=
            List.mem_toFinset.mp (hP₁_fs_eq ▸ mem_insert_of_mem (List.mem_toFinset.mpr hxR))
          rcases hP₁_U x hxU hxP₁ with rfl | hxp₁
          · exact absurd hxR hv₁_not_P₁'
          · exact ⟨hP₁'_ne, Or.inr (hxp₁.trans hP₁'_lt.symm)⟩
        · exact hEnd.2 x hxU R ((h1_mem R).mp ((h2_mem R).mp hRr).1).1 hxR
  have hv₁_U₁ : v₁ ∈ U₁ := mem_erase.mpr ⟨h01_ne.symm, hv₁⟩
  have hPart_v₁ : partnerOf pc₁ hEnd₁ v₁ hv₁_U₁ = p₀ := by
    have hv₁_in_P₀' : v₁ ∈ P₀' := hP₀'_lt ▸ List.getLast_mem hP₀'_ne
    obtain ⟨wne, _, hspec⟩ := partnerOf_spec pc₁ hEnd₁ hv₁_U₁ List.mem_cons_self hv₁_in_P₀'
    rw [hspec]; dsimp [otherEnd]
    have hhd_w : P₀'.head wne = p₀ := hP₀'_hd
    rw [hhd_w]
    exact ite_eq_right_iff.mpr fun h => absurd h hNotSame.symm
  have hp₀_ne_v₀ : p₀ ≠ v₀ := partnerOf_ne_self pc hGe2 hEnd hv₀
  have hp₁_ne_v₀ : p₁ ≠ v₀ := fun hEq =>
    Finset.disjoint_left.mp hDisjP₀P₁
      (List.mem_toFinset.mpr hv₀_mem)
      (hEq ▸ List.mem_toFinset.mpr (partnerOf_mem_path pc hEnd hv₁ hP₁_in hv₁_mem))
  have hp₀_iff : p₀ ∈ U₁ ↔ p₀ ∈ U :=
    mem_erase.trans (and_iff_right hp₀_ne_v₀)
  have hp₁_iff : p₁ ∈ U₁ ↔ p₁ ∈ U :=
    mem_erase.trans (and_iff_right hp₁_ne_v₀)
  have hRestProps : ∀ R ∈ rest,
      R ∈ pc.paths ∧ v₀ ∉ R ∧ v₁ ∉ R ∧
      (∀ hR : R ≠ [], (R.head hR ∈ U₁ ↔ R.head hR ∈ U) ∧ (R.getLast hR ∈ U₁ ↔ R.getLast hR ∈ U)) ∧
      pathWStar A_pts U₁ R = pathWStar A_pts U R ∧
      (IsBadHalfShort A_pts U₁ R ↔ IsBadHalfShort A_pts U R) := by
    intro R hR
    have hR_in : R ∈ pc.paths := ((h1_mem R).mp ((h2_mem R).mp hR).1).1
    have hR_ne : R ≠ [] := (pc.all_costOne R hR_in).1
    have hv₀_not_R : v₀ ∉ R := fun h =>
      Finset.disjoint_left.mp (h1_disj R ((h2_mem R).mp hR).1)
        (List.mem_toFinset.mpr hv₀_mem) (List.mem_toFinset.mpr h)
    have hv₁_not_R : v₁ ∉ R := fun h =>
      Finset.disjoint_left.mp (h2_disj R hR)
        (List.mem_toFinset.mpr hv₁_mem) (List.mem_toFinset.mpr h)
    have hhd_iff : R.head hR_ne ∈ U₁ ↔ R.head hR_ne ∈ U :=
      mem_erase.trans (and_iff_right (fun hEq => hv₀_not_R (hEq ▸ List.head_mem hR_ne)))
    have hlt_iff : R.getLast hR_ne ∈ U₁ ↔ R.getLast hR_ne ∈ U :=
      mem_erase.trans (and_iff_right (fun hEq => hv₀_not_R (hEq ▸ List.getLast_mem hR_ne)))
    obtain ⟨hw, _, _, _, hbad⟩ :=
      untouched_path_invariants A_pts U₁ U (hGe2 R hR_in) hR_ne hhd_iff hlt_iff
    exact ⟨hR_in, hv₀_not_R, hv₁_not_R, fun _ => ⟨hhd_iff, hlt_iff⟩, hw, hbad⟩
  -- Potential changes for P₀' vs P₀ and P₁' vs P₁
  have hW_P₀_eq : pathWStar A_pts U P₀ = pathWStar A_pts U L₀ := by
    dsimp [L₀]; rw [pathWStar_reverse]
    rcases hF₀_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathWStar_reverse]]
  have hW_P₁_eq : pathWStar A_pts U P₁ = pathWStar A_pts U (v₁ :: n1 :: tl) := by
    rw [← hL1_def]
    rcases hF₁_or with hEq | hEq <;> [rw [hEq]; rw [hEq, pathWStar_reverse]]
  have hW0_diff : pathWStar A_pts U₁ P₀' ≤ pathWStar A_pts U L₀ := by
    by_cases hp₀U : p₀ ∈ U
    · rw [pathWStar_of_both_mem_U A_pts U hL₀2 hL₀_ne (hL₀_hd ▸ hp₀U) (hL₀_lt ▸ hv₀),
        pathWStar_of_both_mem_U A_pts U₁ (by omega) hP₀'_ne (hP₀'_hd ▸ hp₀_iff.mpr hp₀U) (hP₀'_lt ▸ hv₁_U₁)]
    · rw [pathWStar_of_head_notMem_last_mem A_pts U hL₀2 hL₀_ne (hL₀_hd ▸ hp₀U) (hL₀_lt ▸ hv₀),
        pathWStar_of_head_notMem_last_mem A_pts U₁ (by omega) hP₀'_ne
          (hP₀'_hd ▸ fun h => hp₀U (hp₀_iff.mp h)) (hP₀'_lt ▸ hv₁_U₁)]
      exact endPsi_empty_append_le A_pts hL₀2 [v₁]
  have hW1_diff : pathWStar A_pts U₁ P₁' ≤ pathWStar A_pts U (v₁ :: n1 :: tl) - 3 := by
    have hL1_2 : 2 ≤ (v₁ :: n1 :: tl).length := by simp
    have hL1_ne : v₁ :: n1 :: tl ≠ [] := List.cons_ne_nil _ _
    have hL1_lt : (v₁ :: n1 :: tl).getLast hL1_ne = p₁ := by
      rw [List.getLast_cons hP₁'_ne]; exact hP₁'_lt
    by_cases hp₁U : p₁ ∈ U
    · rw [pathWStar_of_both_mem_U A_pts U hL1_2 hL1_ne hv₁ (hL1_lt ▸ hp₁U),
        pathWStar_of_head_notMem_last_mem A_pts U₁ hRem2 hP₁'_ne
          (by rw [hP₁'_hd]; exact hn1_not_U₁)
          (by rw [hP₁'_lt]; exact hp₁_iff.mpr hp₁U)]
      rcases tl with _ | ⟨w2, tl2⟩
      · simp at hRem2
      · dsimp [P₁', endPsi]; simp [hn1A]
    · rw [pathWStar_of_head_mem_last_notMem A_pts U hL1_2 hL1_ne hv₁ (hL1_lt ▸ hp₁U),
        pathWStar_eq_neg_six A_pts U₁ hRem2 hP₁'_ne
          (by rw [hP₁'_hd]; exact hn1_not_U₁)
          (by rw [hP₁'_lt]; exact fun h => hp₁U (hp₁_iff.mp h))
          (Or.inl (by rw [hP₁'_hd]; exact hn1A))]
      have := neg_three_le_endPsi A_pts ∅ (v₁ :: n1 :: tl).reverse
      omega
  have hLenPaths : pc₁.paths.length = pc.paths.length := by
    change (P₀' :: P₁' :: rest).length = pc.paths.length
    simp only [List.length_cons]; dsimp [rest]; omega
  have hCardU₁ : U₁.card + 1 = U.card := Finset.card_erase_add_one hv₀
  refine ⟨pc₁, hEnd₁, ?_, ?_, ?_, hPart_v₁, ?_⟩
  · intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hR1
    · omega
    · rcases List.mem_cons.mp hR1 with rfl | hRr
      · exact hRem2
      · exact hGe2 P' (hRestProps P' hRr).1
  · intro P' hP' hP'_ne hlen2 hhd_U₁ hlt_U₁
    rcases List.mem_cons.mp hP' with rfl | hR1
    · exact absurd hlen2 (by omega)
    · rcases List.mem_cons.mp hR1 with rfl | hRr
      · exact absurd (hP₁'_hd ▸ hhd_U₁) hn1_not_U₁
      · obtain ⟨hR_in, _, _, hends_iff, _⟩ := hRestProps P' hRr
        exact ⟨hR_in, (hends_iff hP'_ne).1.mp hhd_U₁, (hends_iff hP'_ne).2.mp hlt_U₁⟩
  · intro P' hP' hbad'
    rcases List.mem_cons.mp hP' with rfl | hR1
    · exact absurd hbad'.1 (by omega)
    · rcases List.mem_cons.mp hR1 with rfl | hRr
      · exfalso
        rcases hbad' with ⟨_, hne', h1 | h2⟩
        · exact hn1_not_U₁ (hP₁'_hd ▸ h1.1)
        · exact h2.2.2 (hP₁'_hd ▸ hn1A)
      · obtain ⟨h1, h2, h3', _, _, hbad_iff⟩ := hRestProps P' hRr
        exact ⟨h1, h2, h3', hbad_iff.mp hbad'⟩
  · change 9 * ((P₀' :: P₁' :: rest).length : ℤ) + ((P₀' :: P₁' :: rest).map (pathWStar A_pts U₁)).sum -
        3 * (U₁.card : ℤ) ≤
      9 * (pc.paths.length : ℤ) + (pc.paths.map (pathWStar A_pts U)).sum - 3 * (U.card : ℤ)
    have hLP : (P₀' :: P₁' :: rest).length = pc.paths.length := hLenPaths
    rw [hLP, h1_sum (pathWStar A_pts U), h2_sum (pathWStar A_pts U)]
    simp only [List.map_cons, List.sum_cons]
    change 9 * (pc.paths.length : ℤ) +
        (pathWStar A_pts U₁ P₀' + (pathWStar A_pts U₁ P₁' + (rest.map (pathWStar A_pts U₁)).sum)) -
        3 * (U₁.card : ℤ) ≤
      9 * (pc.paths.length : ℤ) +
        (pathWStar A_pts U P₀ + (pathWStar A_pts U P₁ + (rest.map (pathWStar A_pts U)).sum)) -
        3 * (U.card : ℤ)
    rw [List.map_congr_left (fun R hR => (hRestProps R hR).2.2.2.2.1), hW_P₀_eq, hW_P₁_eq]
    omega

/-!
## Cycle Parity & Sublist Utilities
-/

lemma even_card_of_fixedPointFree_invol {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (A : Finset α) (g : ∀ x ∈ A, α),
      A.card ≤ k →
      (∀ (x : α) (hx : x ∈ A),
        ∃ hg : g x hx ∈ A, g x hx ≠ x ∧ g (g x hx) hg = x) →
      A.card % 2 = 0
  | k, A, g, hk, hInv => by
    by_cases hne : A.Nonempty
    · rcases hne with ⟨x, hx⟩
      obtain ⟨hgx, hne_gx, hgg⟩ := hInv x hx
      let y := g x hx
      have hy_er : y ∈ A.erase x := mem_erase.mpr ⟨hne_gx, hgx⟩
      let A' := (A.erase x).erase y
      have hcard : A'.card + 2 = A.card := by
        have h1 := Finset.card_erase_add_one hy_er
        have h2 := Finset.card_erase_add_one hx
        dsimp [A']; omega
      cases k with
      | zero => omega
      | succ k' =>
        have hSubA' : A' ⊆ A := Subset.trans (erase_subset _ _) (erase_subset _ _)
        let g' : ∀ z ∈ A', α := fun z hz => g z (hSubA' hz)
        have hInv' : ∀ (z : α) (hz : z ∈ A'),
            ∃ hgz : g' z hz ∈ A', g' z hz ≠ z ∧ g' (g' z hz) hgz = z := by
          intro z hz
          have hz_ne_y : z ≠ y := (mem_erase.mp hz).1
          have hz_ne_x : z ≠ x := (mem_erase.mp (mem_erase.mp hz).2).1
          have hzA : z ∈ A := hSubA' hz
          obtain ⟨hgzA, hne_gz, hggz⟩ := hInv z hzA
          have hgz_ne_x : g z hzA ≠ x := by
            intro hEq
            have : g (g z hzA) hgzA = y := by congr 1
            exact hz_ne_y (hggz.symm.trans this)
          have hgz_ne_y : g z hzA ≠ y := by
            intro hEq
            have hproof : g (g z hzA) hgzA = g y hgx := by congr 1
            exact hz_ne_x (hggz.symm.trans (hproof.trans hgg))
          have hgzA' : g' z hz ∈ A' := mem_erase.mpr ⟨hgz_ne_y, mem_erase.mpr ⟨hgz_ne_x, hgzA⟩⟩
          exact ⟨hgzA', hne_gz, hggz⟩
        have ih := even_card_of_fixedPointFree_invol k' A' g' (by omega) hInv'
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp

def cycleSublist {N : ℕ} (B : SimpleCycle N) :
    ∀ (start count : ℕ), start + count ≤ B.len → List (Fin N)
  | _, 0, _ => []
  | start, count + 1, h =>
    B.verts ⟨start, by omega⟩ :: cycleSublist B (start + 1) count (by omega)

lemma cycleSublist_props {N : ℕ} {c : Sym2 (Fin N) → ℝ} (B : SimpleCycle N)
    (hcB : ∀ (i : Fin B.len), i.1 + 1 < B.len → c (B.edge i) = 1) :
    ∀ (start count : ℕ) (h : start + count ≤ B.len),
      (cycleSublist B start count h).length = count ∧
      (cycleSublist B start count h).Nodup ∧
      (∀ e ∈ openChainEdges (cycleSublist B start count h), c e = 1) ∧
      (∀ z, z ∈ cycleSublist B start count h ↔
        ∃ k : Fin B.len, start ≤ k.1 ∧ k.1 < start + count ∧ z = B.verts k) ∧
      (∀ e ∈ openChainEdges (cycleSublist B start count h),
        ∃ k : ℕ, ∃ hk : k + 1 < B.len, start ≤ k ∧ k + 1 < start + count ∧
          e = s(B.verts ⟨k, Nat.lt_of_succ_lt hk⟩, B.verts ⟨k + 1, hk⟩))
  | start, 0, _ => by
    refine ⟨rfl, List.Pairwise.nil, by simp [cycleSublist, openChainEdges], ?_,
      by simp [cycleSublist, openChainEdges]⟩
    intro z; simp only [cycleSublist, List.not_mem_nil, false_iff, not_exists]
    rintro k ⟨_, _, _⟩; omega
  | start, count + 1, h => by
    obtain ⟨ih_len, ih_nd, ih_cost, ih_mem, ih_edges⟩ :=
      cycleSublist_props B hcB (start + 1) count (by omega)
    have hnot_head : B.verts ⟨start, by omega⟩ ∉ cycleSublist B (start + 1) count (by omega) := by
      intro hin
      obtain ⟨k, hk1, _, hEq⟩ := (ih_mem _).mp hin
      have hval : start = k.1 := congrArg Fin.val (B.inj hEq)
      omega
    have hmem_iff : ∀ z, z ∈ B.verts ⟨start, by omega⟩ :: cycleSublist B (start + 1) count (by omega) ↔
        ∃ k : Fin B.len, start ≤ k.1 ∧ k.1 < start + (count + 1) ∧ z = B.verts k := by
      intro z
      simp only [List.mem_cons, ih_mem]
      constructor
      · rintro (rfl | ⟨k, hk1, hk2, rfl⟩)
        · exact ⟨⟨start, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
        · exact ⟨k, by omega, by omega, rfl⟩
      · rintro ⟨k, hk1, hk2, rfl⟩
        by_cases hks : k.1 = start
        · left; congr 1; ext; exact hks
        · right; exact ⟨k, by omega, by omega, rfl⟩
    have hcost_edges :
        (∀ e ∈ openChainEdges (cycleSublist B start (count + 1) h), c e = 1) ∧
        (∀ e ∈ openChainEdges (cycleSublist B start (count + 1) h),
          ∃ k : ℕ, ∃ hk : k + 1 < B.len, start ≤ k ∧ k + 1 < start + (count + 1) ∧
            e = s(B.verts ⟨k, Nat.lt_of_succ_lt hk⟩, B.verts ⟨k + 1, hk⟩)) := by
      cases count with
      | zero => simp [cycleSublist, openChainEdges]
      | succ c' =>
        constructor
        · intro e he
          change e ∈ s(B.verts ⟨start, by omega⟩, B.verts ⟨start + 1, by omega⟩) ::
            openChainEdges (cycleSublist B (start + 1) (c' + 1) (by omega)) at he
          rcases List.mem_cons.mp he with rfl | hetl
          · have hedge_eq :
                B.edge ⟨start, by omega⟩ =
                  s(B.verts ⟨start, by omega⟩, B.verts ⟨start + 1, by omega⟩) := by
              dsimp [SimpleCycle.edge, SimpleCycle.next]
              congr 2; ext; dsimp
              exact Nat.mod_eq_of_lt (by omega)
            rw [← hedge_eq]; exact hcB ⟨start, by omega⟩ (by dsimp; omega)
          · exact ih_cost e hetl
        · intro e he
          change e ∈ s(B.verts ⟨start, by omega⟩, B.verts ⟨start + 1, by omega⟩) ::
            openChainEdges (cycleSublist B (start + 1) (c' + 1) (by omega)) at he
          rcases List.mem_cons.mp he with rfl | hetl
          · exact ⟨start, by omega, le_rfl, by omega, rfl⟩
          · obtain ⟨k, hk, hk1, hk2, rfl⟩ := ih_edges e hetl
            exact ⟨k, hk, by omega, by omega, rfl⟩
    exact ⟨by simp [cycleSublist, ih_len],
      List.nodup_cons.mpr ⟨hnot_head, ih_nd⟩,
      hcost_edges.1,
      hmem_iff,
      hcost_edges.2⟩

end TruthMines.Results.MetricTSPOneTwoGap
