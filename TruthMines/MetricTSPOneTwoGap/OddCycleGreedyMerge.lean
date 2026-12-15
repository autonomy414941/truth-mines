import TruthMines.MetricTSPOneTwoGap.OneEdgeGraphDecomposition

/-!
# Greedy Path & Odd-Cycle Merging on Disjoint Cost-`1` Path Covers (QSWvZ Lemma 3.1)

Formalizes endpoint-preserving single-edge path merges on `PathCover c S`, greedy `⌊L / 3⌋`
merging along an open cost-`1` vertex chain, and greedy `⌈|A| / 3⌉ = (A.len + 2) / 3` merging
around an odd cost-`1` simple cycle `A` via fixed-point-free involution parity and `A.len % 3`
lookahead.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPOneTwoGap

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
        cases P with
        | nil => exact absurd rfl hP
        | cons a tl =>
          cases tl with
          | nil => exact absurd rfl hne1
          | cons b tl' => simp
      cases P with
      | nil => exact absurd rfl hP
      | cons a tl =>
        cases tl with
        | nil => simp at hge2
        | cons b tl' =>
          have hmem : (b :: tl').getLast (List.cons_ne_nil b tl') ∈ b :: tl' :=
            List.getLast_mem (List.cons_ne_nil b tl')
          have hlast : (a :: b :: tl').getLast hP =
              (b :: tl').getLast (List.cons_ne_nil b tl') :=
            List.getLast_cons (List.cons_ne_nil b tl')
          have ha : a = (b :: tl').getLast (List.cons_ne_nil b tl') := hlast ▸ h1
          exact (List.nodup_cons.mp hnd).1 (ha ▸ hmem)
    rcases hu with rfl | rfl
    · simp [← h1, hlen1]
    · simp [← h1, hlen1]
  · have hlen_ne1 : P.length ≠ 1 := by
      intro hl1
      cases P with
      | nil => exact absurd rfl hP
      | cons a tl =>
        cases tl with
        | nil => exact h1 rfl
        | cons b tl' => simp at hl1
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

private lemma erase_nodup_props {N : ℕ} :
    ∀ (L : List (List (Fin N))) (_hnd : L.Nodup)
      (_hpw : L.Pairwise (fun A B => Disjoint A.toFinset B.toFinset))
      {X : List (Fin N)} (_hX : X ∈ L),
      (L.erase X).Nodup ∧
      (L.erase X).length + 1 = L.length ∧
      (∀ Y, Y ∈ L.erase X ↔ Y ∈ L ∧ Y ≠ X) ∧
      (L.erase X).Pairwise (fun A B => Disjoint A.toFinset B.toFinset) ∧
      (∀ Y ∈ L.erase X, Disjoint X.toFinset Y.toFinset) ∧
      pathListUnion L = X.toFinset ∪ pathListUnion (L.erase X)
  | [], _, _, _, hX => by simp at hX
  | A :: tl, hnd, hpw, X, hX => by
    classical
    rcases List.nodup_cons.mp hnd with ⟨hA_not, hnd_tl⟩
    rcases List.pairwise_cons.mp hpw with ⟨hA_disj, hpw_tl⟩
    by_cases hXA : X = A
    · subst hXA
      simp only [List.erase_cons_head]
      refine ⟨hnd_tl, rfl, ?_, hpw_tl, hA_disj, rfl⟩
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
      obtain ⟨ih_nd, ih_len, ih_mem, ih_pw, ih_disj, ih_un⟩ :=
        erase_nodup_props tl hnd_tl hpw_tl hX_tl
      have hErase : (A :: tl).erase X = A :: tl.erase X :=
        List.erase_cons_tail (by simp [hAX])
      rw [hErase]
      refine ⟨List.nodup_cons.mpr ⟨fun h => hA_not ((ih_mem A).mp h).1, ih_nd⟩,
        by simp only [List.length_cons]; omega,
        ?_,
        List.pairwise_cons.mpr ⟨fun Y hY => hA_disj Y ((ih_mem Y).mp hY).1, ih_pw⟩,
        ?_,
        ?_⟩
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

private lemma orient_end {N : ℕ} {c : Sym2 (Fin N) → ℝ} {P : List (Fin N)}
    (hCost : IsCostOnePath c P) {a : Fin N} (ha : a = P.head hCost.1 ∨ a = P.getLast hCost.1) :
    ∃ L : List (Fin N),
      IsCostOnePath c L ∧
      L.toFinset = P.toFinset ∧
      (∀ hL : L ≠ [], L.getLast hL = a ∧ L.head hL = otherEnd P hCost.1 a) := by
  classical
  by_cases hlast : a = P.getLast hCost.1
  · refine ⟨P, hCost, rfl, fun hL => ⟨hlast.symm, ?_⟩⟩
    dsimp [otherEnd]
    by_cases hhd : a = P.head hCost.1
    · simp [hhd, ← hlast]
    · simp [hhd]
  · have hhd : a = P.head hCost.1 := ha.elim id (fun h => absurd h hlast)
    refine ⟨P.reverse, hCost.reverse, by simp, fun hL => ⟨?_, ?_⟩⟩
    · simp [hhd]
    · dsimp [otherEnd]
      simp [hhd]

private lemma orient_start {N : ℕ} {c : Sym2 (Fin N) → ℝ} {P : List (Fin N)}
    (hCost : IsCostOnePath c P) {b : Fin N} (hb : b = P.head hCost.1 ∨ b = P.getLast hCost.1) :
    ∃ L : List (Fin N),
      IsCostOnePath c L ∧
      L.toFinset = P.toFinset ∧
      (∀ hL : L ≠ [], L.head hL = b ∧ L.getLast hL = otherEnd P hCost.1 b) := by
  classical
  by_cases hhd : b = P.head hCost.1
  · refine ⟨P, hCost, rfl, fun hL => ⟨hhd.symm, ?_⟩⟩
    dsimp [otherEnd]; simp [hhd]
  · have hlast : b = P.getLast hCost.1 := hb.elim (fun h => absurd h hhd) id
    refine ⟨P.reverse, hCost.reverse, by simp, fun hL => ⟨?_, ?_⟩⟩
    · simp [hlast]
    · dsimp [otherEnd]; simp [hhd]

/-- **Single-Edge Path-Cover Merge Lemma**:
Merging two endpoints `a ≠ b` in `U` with `partnerOf pc hEnd a ha ≠ b` along a cost-`1` edge
`s(a, b)` decreases `pc.paths.length` by `1`, preserves `IsEndpointSet` on `(U.erase a).erase b`,
and updates endpoint partners cleanly. -/
theorem merge_endpoints {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    {a b : Fin N} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hNotSame : partnerOf pc hEnd a ha ≠ b) (hEdge1 : c s(a, b) = 1) :
    ∃ (pc' : PathCover c S) (hEnd' : IsEndpointSet pc' ((U.erase a).erase b)),
      pc'.paths.length + 1 = pc.paths.length ∧
      ∀ x (hx' : x ∈ (U.erase a).erase b),
        partnerOf pc' hEnd' x hx' =
          if x = partnerOf pc hEnd a ha then partnerOf pc hEnd b hb
          else if x = partnerOf pc hEnd b hb then partnerOf pc hEnd a ha
          else partnerOf pc hEnd x (erase_subset _ _ (erase_subset _ _ hx')) := by
  classical
  obtain ⟨Pa, hPa_in, hPa_ne, ha_end⟩ := hEnd.1 a ha
  obtain ⟨Pb, hPb_in, hPb_ne, hb_end⟩ := hEnd.1 b hb
  have ha_mem : a ∈ Pa := ha_end.elim (fun h => h ▸ List.head_mem hPa_ne) (fun h => h ▸ List.getLast_mem hPa_ne)
  have hb_mem : b ∈ Pb := hb_end.elim (fun h => h ▸ List.head_mem hPb_ne) (fun h => h ▸ List.getLast_mem hPb_ne)
  obtain ⟨_, _, hpart_a⟩ := partnerOf_spec pc hEnd ha hPa_in ha_mem
  obtain ⟨_, _, hpart_b⟩ := partnerOf_spec pc hEnd hb hPb_in hb_mem
  have hPa_ne_Pb : Pa ≠ Pb := by
    intro hEq
    subst hEq
    have hb_end_Pa : b = Pa.head hPa_ne ∨ b = Pa.getLast hPa_ne := by
      obtain ⟨_, h1⟩ := hEnd.2 b hb Pa hPa_in hb_mem
      exact h1
    apply hNotSame
    rw [hpart_a]
    dsimp [otherEnd]
    rcases ha_end with h1 | h1 <;> rcases hb_end_Pa with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · simp [h1, h2]
    · have hnot : a ≠ Pa.head hPa_ne := fun h => hab (h.trans h2.symm)
      simp [hnot, h2]
    · exact absurd (h1.trans h2.symm) hab
  obtain ⟨La, hLa_cost, hLa_fs, hLa_ends⟩ := orient_end (pc.all_costOne Pa hPa_in) ha_end
  obtain ⟨Lb, hLb_cost, hLb_fs, hLb_ends⟩ := orient_start (pc.all_costOne Pb hPb_in) hb_end
  obtain ⟨h1_nd, h1_len, h1_mem, h1_pw, h1_disj, h1_un⟩ :=
    erase_nodup_props pc.paths pc.paths_nodup pc.pairwise_disj hPa_in
  have hPb_er1 : Pb ∈ pc.paths.erase Pa := (h1_mem Pb).mpr ⟨hPb_in, hPa_ne_Pb.symm⟩
  obtain ⟨_, h2_len, h2_mem, h2_pw, h2_disj, h2_un⟩ :=
    erase_nodup_props (pc.paths.erase Pa) h1_nd h1_pw hPb_er1
  have hDisjPaPb : Disjoint Pa.toFinset Pb.toFinset := h1_disj Pb hPb_er1
  have hDisjLaLb : Disjoint La.toFinset Lb.toFinset := by rwa [hLa_fs, hLb_fs]
  have hPab_cost : IsCostOnePath c (La ++ Lb) :=
    hLa_cost.append hLb_cost hDisjLaLb (by
      rw [(hLa_ends hLa_cost.1).1, (hLb_ends hLb_cost.1).1]; exact hEdge1)
  let Pab := La ++ Lb
  have hPab_ne : Pab ≠ [] := hPab_cost.1
  have hPab_fs : Pab.toFinset = Pa.toFinset ∪ Pb.toFinset := by
    dsimp [Pab]; rw [List.toFinset_append, hLa_fs, hLb_fs]
  have hPab_hd : Pab.head hPab_ne = partnerOf pc hEnd a ha := by
    have h1 : (La ++ Lb).head hPab_ne = La.head hLa_cost.1 := head_append_left La Lb hLa_cost.1
    rw [h1, (hLa_ends hLa_cost.1).2, hpart_a]
  have hPab_lt : Pab.getLast hPab_ne = partnerOf pc hEnd b hb := by
    have h1 : (La ++ Lb).getLast hPab_ne = Lb.getLast hLb_cost.1 :=
      getLast_append_right La Lb hLb_cost.1
    rw [h1, (hLb_ends hLb_cost.1).2, hpart_b]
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
  have hU'_char : ∀ x ∈ (U.erase a).erase b,
      (x ∈ Pa → x = partnerOf pc hEnd a ha) ∧ (x ∈ Pb → x = partnerOf pc hEnd b hb) := by
    intro x hx'
    have hxb : x ≠ b := (mem_erase.mp hx').1
    have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx').2).1
    have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
    constructor
    · intro hxPa
      obtain ⟨_, hx_end⟩ := hEnd.2 x hxU Pa hPa_in hxPa
      rw [hpart_a]; dsimp [otherEnd]
      rcases ha_end with h1 | h1 <;> rcases hx_end with h2 | h2
      · exact absurd (h2.trans h1.symm) hxa
      · simp [h1, h2]
      · have hnot : a ≠ Pa.head hPa_ne := fun h => hxa (h2.trans h.symm)
        simp [hnot, h2]
      · exact absurd (h2.trans h1.symm) hxa
    · intro hxPb
      obtain ⟨_, hx_end⟩ := hEnd.2 x hxU Pb hPb_in hxPb
      rw [hpart_b]; dsimp [otherEnd]
      rcases hb_end with h1 | h1 <;> rcases hx_end with h2 | h2
      · exact absurd (h2.trans h1.symm) hxb
      · simp [h1, h2]
      · have hnot : b ≠ Pb.head hPb_ne := fun h => hxb (h2.trans h.symm)
        simp [hnot, h2]
      · exact absurd (h2.trans h1.symm) hxb
  have hEnd' : IsEndpointSet pc' ((U.erase a).erase b) := by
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
  have hPa_part_ne_Pb_part : partnerOf pc hEnd a ha ≠ partnerOf pc hEnd b hb := by
    intro hEq
    have h_in_a : partnerOf pc hEnd a ha ∈ Pa.toFinset :=
      List.mem_toFinset.mpr (partnerOf_mem_path pc hEnd ha hPa_in ha_mem)
    have h_in_b : partnerOf pc hEnd b hb ∈ Pb.toFinset :=
      List.mem_toFinset.mpr (partnerOf_mem_path pc hEnd hb hPb_in hb_mem)
    exact Finset.disjoint_left.mp hDisjPaPb h_in_a (hEq ▸ h_in_b)
  refine ⟨pc', hEnd', ?_, ?_⟩
  · change (Pab :: rest).length + 1 = pc.paths.length
    simp only [List.length_cons]
    dsimp [rest]
    omega
  · intro x hx'
    have hxU : x ∈ U := erase_subset _ _ (erase_subset _ _ hx')
    by_cases hxa_p : x = partnerOf pc hEnd a ha
    · have hx_in_Pab : x ∈ Pab := hxa_p ▸ hPab_hd ▸ List.head_mem hPab_ne
      obtain ⟨_, _, hspec'⟩ := partnerOf_spec pc' hEnd' hx' List.mem_cons_self hx_in_Pab
      rw [hspec']
      dsimp [otherEnd]
      simp [hPab_hd, hPab_lt, hxa_p]
    · by_cases hxb_p : x = partnerOf pc hEnd b hb
      · have hx_in_Pab : x ∈ Pab := hxb_p ▸ hPab_lt ▸ List.getLast_mem hPab_ne
        obtain ⟨_, _, hspec'⟩ := partnerOf_spec pc' hEnd' hx' List.mem_cons_self hx_in_Pab
        rw [hspec']
        dsimp [otherEnd]
        simp [hPab_hd, hPab_lt, hxb_p]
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

/-- **Greedy Open-Chain Merge Lemma (QSWvZ Lemma 3.1, Path Case)**:
Along any duplicate-free cost-`1` vertex chain `L` inside `U`, greedy merging performs at least
`L.length / 3` merges while preserving `IsEndpointSet` on `U \ L.toFinset`. -/
theorem greedy_path_merge {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)} :
    ∀ (L : List (Fin N)) {pc : PathCover c S} {U : Finset (Fin N)},
      L.Nodup →
      (∀ e ∈ openChainEdges L, c e = 1) →
      L.toFinset ⊆ U →
      IsEndpointSet pc U →
      ∃ pc' : PathCover c S,
        IsEndpointSet pc' (U \ L.toFinset) ∧
        pc'.paths.length + L.length / 3 ≤ pc.paths.length
  | [], pc, U, _, _, _, hEnd =>
    ⟨pc, by simpa using hEnd, by simp⟩
  | [v₀], pc, U, _, _, _, hEnd =>
    ⟨pc, hEnd.mono sdiff_subset, by simp⟩
  | [v₀, v₁], pc, U, _, _, _, hEnd =>
    ⟨pc, hEnd.mono sdiff_subset, by simp⟩
  | v₀ :: v₁ :: v₂ :: rest, pc, U, hnd, hCost, hSubU, hEnd => by
    classical
    rcases List.nodup_cons.mp hnd with ⟨hv₀_not, hnd₁⟩
    rcases List.nodup_cons.mp hnd₁ with ⟨hv₁_not, hnd₂⟩
    rcases List.nodup_cons.mp hnd₂ with ⟨hv₂_not, hnd_rest⟩
    have hv₀_ne_v₁ : v₀ ≠ v₁ := fun h => hv₀_not (by simp [h])
    have hv₀_ne_v₂ : v₀ ≠ v₂ := fun h => hv₀_not (by simp [h])
    have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h => hv₁_not (by simp [h])
    have hv₀U : v₀ ∈ U := hSubU (by simp)
    have hv₁U : v₁ ∈ U := hSubU (by simp)
    have hv₂U : v₂ ∈ U := hSubU (by simp)
    have hc01 : c s(v₀, v₁) = 1 := hCost s(v₀, v₁) (by simp [openChainEdges])
    have hc12 : c s(v₁, v₂) = 1 := hCost s(v₁, v₂) (by simp [openChainEdges])
    by_cases hp01 : partnerOf pc hEnd v₀ hv₀U ≠ v₁
    · obtain ⟨pc₁, hEnd₁, hlen₁, _⟩ :=
        merge_endpoints pc hEnd hv₀U hv₁U hv₀_ne_v₁ hp01 hc01
      have hSub₁ : (v₂ :: rest).toFinset ⊆ (U.erase v₀).erase v₁ := by
        intro z hz
        have hz_mem : z ∈ v₂ :: rest := List.mem_toFinset.mp hz
        have hz_ne1 : z ≠ v₁ := fun h => hv₁_not (h ▸ hz_mem)
        have hz_ne0 : z ≠ v₀ := fun h => hv₀_not (List.mem_cons_of_mem v₁ (h ▸ hz_mem))
        exact mem_erase.mpr ⟨hz_ne1, mem_erase.mpr ⟨hz_ne0, hSubU (List.mem_toFinset.mpr (by simp [hz_mem]))⟩⟩
      have hCost₁ : ∀ e ∈ openChainEdges (v₂ :: rest), c e = 1 := fun e he =>
        hCost e (by
          change e ∈ s(v₀, v₁) :: s(v₁, v₂) :: openChainEdges (v₂ :: rest)
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
      obtain ⟨pc', hEnd', hlen'⟩ := greedy_path_merge (v₂ :: rest) hnd₂ hCost₁ hSub₁ hEnd₁
      have hSubSdiff : U \ (v₀ :: v₁ :: v₂ :: rest).toFinset ⊆
          ((U.erase v₀).erase v₁) \ (v₂ :: rest).toFinset := by
        intro z hz
        rcases mem_sdiff.mp hz with ⟨hzU, hzNot⟩
        simp only [List.toFinset_cons, mem_insert, not_or] at hzNot
        rcases hzNot with ⟨hne0, hne1, hne2, hnotRest⟩
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne1, mem_erase.mpr ⟨hne0, hzU⟩⟩, ?_⟩
        simp [hne2, hnotRest]
      refine ⟨pc', hEnd'.mono hSubSdiff, ?_⟩
      simp only [List.length_cons] at hlen' ⊢
      omega
    · push Not at hp01
      have hp10 : partnerOf pc hEnd v₁ hv₁U = v₀ :=
        partnerOf_symm pc hEnd hv₀U hv₁U hp01
      have hp12 : partnerOf pc hEnd v₁ hv₁U ≠ v₂ := by
        rw [hp10]; exact hv₀_ne_v₂
      obtain ⟨pc₁, hEnd₁, hlen₁, _⟩ :=
        merge_endpoints pc hEnd hv₁U hv₂U hv₁_ne_v₂ hp12 hc12
      have hSub₁ : rest.toFinset ⊆ (U.erase v₁).erase v₂ := by
        intro z hz
        have hz_mem : z ∈ rest := List.mem_toFinset.mp hz
        have hz_ne2 : z ≠ v₂ := fun h => hv₂_not (h ▸ hz_mem)
        have hz_ne1 : z ≠ v₁ := fun h => hv₁_not (List.mem_cons_of_mem v₂ (h ▸ hz_mem))
        exact mem_erase.mpr ⟨hz_ne2, mem_erase.mpr ⟨hz_ne1, hSubU (List.mem_toFinset.mpr (by simp [hz_mem]))⟩⟩
      have hCost₁ : ∀ e ∈ openChainEdges rest, c e = 1 := by
        cases rest with
        | nil => simp [openChainEdges]
        | cons v₃ rtl =>
          intro e he
          apply hCost e
          change e ∈ s(v₀, v₁) :: s(v₁, v₂) :: s(v₂, v₃) :: openChainEdges (v₃ :: rtl)
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
      obtain ⟨pc', hEnd', hlen'⟩ := greedy_path_merge rest hnd_rest hCost₁ hSub₁ hEnd₁
      have hSubSdiff : U \ (v₀ :: v₁ :: v₂ :: rest).toFinset ⊆
          ((U.erase v₁).erase v₂) \ rest.toFinset := by
        intro z hz
        rcases mem_sdiff.mp hz with ⟨hzU, hzNot⟩
        simp only [List.toFinset_cons, mem_insert, not_or] at hzNot
        rcases hzNot with ⟨_, hne1, hne2, hnotRest⟩
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hzU⟩⟩, hnotRest⟩
      refine ⟨pc', hEnd'.mono hSubSdiff, ?_⟩
      simp only [List.length_cons] at hlen' ⊢
      omega

private lemma even_card_of_fixedPointFree_invol {α : Type*} [DecidableEq α] :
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
            have : g (g z hzA) hgzA = y := by
              have hproof : g (g z hzA) hgzA = g x hx := by congr 1
              exact hproof
            exact hz_ne_y (hggz.symm.trans this)
          have hgz_ne_y : g z hzA ≠ y := by
            intro hEq
            have : g (g z hzA) hgzA = x := by
              have hproof : g (g z hzA) hgzA = g y hgx := by congr 1
              exact hproof.trans hgg
            exact hz_ne_x (hggz.symm.trans this)
          have hgzA' : g' z hz ∈ A' := mem_erase.mpr ⟨hgz_ne_y, mem_erase.mpr ⟨hgz_ne_x, hgzA⟩⟩
          exact ⟨hgzA', hne_gz, hggz⟩
        have ih := even_card_of_fixedPointFree_invol k' A' g' (by omega) hInv'
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp

private def cycleSublist {N : ℕ} (B : SimpleCycle N) :
    ∀ (start count : ℕ), start + count ≤ B.len → List (Fin N)
  | _, 0, _ => []
  | start, count + 1, h =>
    B.verts ⟨start, by omega⟩ :: cycleSublist B (start + 1) count (by omega)

private lemma cycleSublist_props {N : ℕ} {c : Sym2 (Fin N) → ℝ} (B : SimpleCycle N)
    (hcB : ∀ i : Fin B.len, c (B.edge i) = 1) :
    ∀ (start count : ℕ) (h : start + count ≤ B.len),
      (cycleSublist B start count h).length = count ∧
      (cycleSublist B start count h).Nodup ∧
      (∀ e ∈ openChainEdges (cycleSublist B start count h), c e = 1) ∧
      (∀ z ∈ cycleSublist B start count h,
        ∃ k : Fin B.len, start ≤ k.1 ∧ k.1 < start + count ∧ z = B.verts k)
  | start, 0, _ => by simp [cycleSublist, openChainEdges]
  | start, count + 1, h => by
    obtain ⟨ih_len, ih_nd, ih_cost, ih_mem⟩ :=
      cycleSublist_props B hcB (start + 1) count (by omega)
    have hmem_all : ∀ z ∈ B.verts ⟨start, by omega⟩ :: cycleSublist B (start + 1) count (by omega),
        ∃ k : Fin B.len, start ≤ k.1 ∧ k.1 < start + (count + 1) ∧ z = B.verts k := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hztl
      · exact ⟨⟨start, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
      · obtain ⟨k, hk1, hk2, hkz⟩ := ih_mem z hztl
        exact ⟨k, by omega, by omega, hkz⟩
    have hnot_head : B.verts ⟨start, by omega⟩ ∉ cycleSublist B (start + 1) count (by omega) := by
      intro hin
      obtain ⟨k, hk1, _, hEq⟩ := ih_mem _ hin
      have hval : start = k.1 := congrArg Fin.val (B.inj hEq)
      omega
    have hcost_all :
        ∀ e ∈ openChainEdges (cycleSublist B start (count + 1) h), c e = 1 := by
      cases count with
      | zero => simp [cycleSublist, openChainEdges]
      | succ c' =>
        intro e he
        change e ∈ s(B.verts ⟨start, by omega⟩, B.verts ⟨start + 1, by omega⟩) ::
          openChainEdges (cycleSublist B (start + 1) (c' + 1) (by omega)) at he
        rcases List.mem_cons.mp he with rfl | hetl
        · have hedge_eq :
              B.edge ⟨start, by omega⟩ =
                s(B.verts ⟨start, by omega⟩, B.verts ⟨start + 1, by omega⟩) := by
            dsimp [SimpleCycle.edge, SimpleCycle.next]
            congr 2; ext; dsimp
            exact Nat.mod_eq_of_lt (by omega)
          rw [← hedge_eq]; exact hcB _
        · exact ih_cost e hetl
    exact ⟨by simp [cycleSublist, ih_len],
      List.nodup_cons.mpr ⟨hnot_head, ih_nd⟩,
      hcost_all,
      hmem_all⟩

/-- **Greedy Odd-Cycle Merge Theorem (QSWvZ Lemma 3.1, Odd-Cycle Case)**:
For any odd cost-`1` simple cycle `A` (`A.len % 2 = 1`) whose vertices lie in `U`, greedy merging
performs at least `(A.len + 2) / 3` merges while preserving `IsEndpointSet` on `U \ A.vertFinset`. -/
theorem greedy_oddCycle_merge {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A : SimpleCycle N) (hOdd : A.len % 2 = 1)
    (hcA : ∀ i : Fin A.len, c (A.edge i) = 1)
    {pc : PathCover c S} {U : Finset (Fin N)}
    (hSubU : A.vertFinset ⊆ U) (hEnd : IsEndpointSet pc U) :
    ∃ pc' : PathCover c S,
      IsEndpointSet pc' (U \ A.vertFinset) ∧
      pc'.paths.length + (A.len + 2) / 3 ≤ pc.paths.length := by
  classical
  have hex_out :
      ∃ u₀ : Fin N, ∃ hu₀A : u₀ ∈ A.vertFinset,
        partnerOf pc hEnd u₀ (hSubU hu₀A) ∉ A.vertFinset.erase u₀ := by
    by_contra hall
    push Not at hall
    let g : ∀ x ∈ A.vertFinset, Fin N := fun x hx => partnerOf pc hEnd x (hSubU hx)
    have hInv : ∀ (x : Fin N) (hx : x ∈ A.vertFinset),
        ∃ hgx : g x hx ∈ A.vertFinset, g x hx ≠ x ∧ g (g x hx) hgx = x := by
      intro x hx
      have hmem_er := hall x hx
      rcases mem_erase.mp hmem_er with ⟨hne_x, hgxA⟩
      refine ⟨hgxA, hne_x, ?_⟩
      exact partnerOf_symm pc hEnd (hSubU hx) (hSubU hgxA) rfl
    have heven := even_card_of_fixedPointFree_invol A.vertFinset.card A.vertFinset g le_rfl hInv
    rw [A.card_vertFinset] at heven
    omega
  rcases hex_out with ⟨u₀, hu₀A, hu₀_out⟩
  rcases mem_image.mp hu₀A with ⟨i₀, _, rfl⟩
  let B := A.rot i₀
  have hB_len : B.len = A.len := rfl
  have hB_odd : B.len % 2 = 1 := hOdd
  have hB_vert : B.vertFinset = A.vertFinset := A.rot_vertFinset i₀
  have hcB : ∀ k : Fin B.len, c (B.edge k) = 1 := by
    intro k; rw [A.rot_edge_eq i₀ k]; exact hcA _
  have hB0_eq : B.verts ⟨0, by have := B.len_ge_three; omega⟩ = A.verts i₀ := by
    dsimp [B, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt i₀.2]
  have hvB_in_U : ∀ k : Fin B.len, B.verts k ∈ U := fun k =>
    hSubU (hB_vert ▸ mem_image.mpr ⟨k, mem_univ k, rfl⟩)
  have h0_out : ∀ (k : Fin B.len), k.1 ≠ 0 →
      partnerOf pc hEnd (B.verts ⟨0, by have := B.len_ge_three; omega⟩) (hvB_in_U _) ≠ B.verts k := by
    intro k hk0 hEq
    have hproof :
        partnerOf pc hEnd (B.verts ⟨0, by have := B.len_ge_three; omega⟩) (hvB_in_U _) =
          partnerOf pc hEnd (A.verts i₀) (hSubU hu₀A) := by
      congr 1
    rw [hproof] at hEq
    have hk_ne_0 : B.verts k ≠ A.verts i₀ := by
      rw [← hB0_eq]
      intro h; have := congrArg Fin.val (B.inj h); dsimp at this; exact hk0 this
    exact hu₀_out (mem_erase.mpr ⟨hk_ne_0, hB_vert ▸ mem_image.mpr ⟨k, mem_univ k, rfl⟩⟩ |> fun h => hEq ▸ h)
  have hmod3 : B.len % 3 = 0 ∨ B.len % 3 = 2 ∨ B.len % 3 = 1 := by omega
  rcases hmod3 with hm0 | hm2 | hm1
  · -- Case B.len % 3 = 0: open chain of length B.len gives B.len / 3 = (B.len + 2) / 3 merges
    let L := cycleSublist B 0 B.len (by omega)
    obtain ⟨hL_len, hL_nd, hL_cost, hL_mem⟩ := cycleSublist_props B hcB 0 B.len (by omega)
    have hL_sub : L.toFinset ⊆ U := by
      intro z hz
      obtain ⟨k, _, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hz)
      exact hvB_in_U k
    obtain ⟨pc', hEnd', hlen'⟩ := greedy_path_merge L hL_nd hL_cost hL_sub hEnd
    have hSubSdiff : U \ A.vertFinset ⊆ U \ L.toFinset := by
      intro z hz
      rcases mem_sdiff.mp hz with ⟨hzU, hzNotA⟩
      refine mem_sdiff.mpr ⟨hzU, fun hzL => ?_⟩
      obtain ⟨k, _, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hzL)
      exact hzNotA (hB_vert ▸ mem_image.mpr ⟨k, mem_univ k, rfl⟩)
    refine ⟨pc', hEnd'.mono hSubSdiff, ?_⟩
    rw [hL_len] at hlen'
    rw [← hB_len]
    omega
  · -- Case B.len % 3 = 2 (B.len ≥ 5): merge (B.verts 0, B.verts 1), then greedy on [2 .. B.len - 1]
    have hlen5 : 5 ≤ B.len := by have := B.len_ge_three; omega
    let idx0 : Fin B.len := ⟨0, by omega⟩
    let idx1 : Fin B.len := ⟨1, by omega⟩
    have hne01 : B.verts idx0 ≠ B.verts idx1 := fun h => by
      have := congrArg Fin.val (B.inj h); dsimp [idx0, idx1] at this; omega
    have hc01 : c s(B.verts idx0, B.verts idx1) = 1 := by
      have : B.edge idx0 = s(B.verts idx0, B.verts idx1) := by
        dsimp [SimpleCycle.edge, SimpleCycle.next, idx0, idx1]
        congr 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
      rw [← this]; exact hcB idx0
    obtain ⟨pc₁, hEnd₁, hlen₁, _⟩ :=
      merge_endpoints pc hEnd (hvB_in_U idx0) (hvB_in_U idx1) hne01
        (h0_out idx1 (by dsimp [idx1]; omega)) hc01
    let L := cycleSublist B 2 (B.len - 2) (by omega)
    obtain ⟨hL_len, hL_nd, hL_cost, hL_mem⟩ := cycleSublist_props B hcB 2 (B.len - 2) (by omega)
    have hL_sub : L.toFinset ⊆ (U.erase (B.verts idx0)).erase (B.verts idx1) := by
      intro z hz
      obtain ⟨k, hk_lo, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hz)
      have hk1 : B.verts k ≠ B.verts idx1 := fun h => by
        have := congrArg Fin.val (B.inj h); dsimp [idx1] at this; omega
      have hk0 : B.verts k ≠ B.verts idx0 := fun h => by
        have := congrArg Fin.val (B.inj h); dsimp [idx0] at this; omega
      exact mem_erase.mpr ⟨hk1, mem_erase.mpr ⟨hk0, hvB_in_U k⟩⟩
    obtain ⟨pc', hEnd', hlen'⟩ := greedy_path_merge L hL_nd hL_cost hL_sub hEnd₁
    have hSubSdiff : U \ A.vertFinset ⊆ ((U.erase (B.verts idx0)).erase (B.verts idx1)) \ L.toFinset := by
      intro z hz
      rcases mem_sdiff.mp hz with ⟨hzU, hzNotA⟩
      have hne1 : z ≠ B.verts idx1 := fun h =>
        hzNotA (h ▸ hB_vert ▸ mem_image.mpr ⟨idx1, mem_univ idx1, rfl⟩)
      have hne0 : z ≠ B.verts idx0 := fun h =>
        hzNotA (h ▸ hB_vert ▸ mem_image.mpr ⟨idx0, mem_univ idx0, rfl⟩)
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne1, mem_erase.mpr ⟨hne0, hzU⟩⟩, fun hzL => ?_⟩
      obtain ⟨k, _, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hzL)
      exact hzNotA (hB_vert ▸ mem_image.mpr ⟨k, mem_univ k, rfl⟩)
    refine ⟨pc', hEnd'.mono hSubSdiff, ?_⟩
    rw [hL_len] at hlen'
    rw [← hB_len]
    omega
  · -- Case B.len % 3 = 1 and B.len % 2 = 1 => 7 ≤ B.len!
    have hlen7 : 7 ≤ B.len := by have := B.len_ge_three; omega
    let idx0 : Fin B.len := ⟨0, by omega⟩
    let idx1 : Fin B.len := ⟨1, by omega⟩
    let idx2 : Fin B.len := ⟨2, by omega⟩
    let idx3 : Fin B.len := ⟨3, by omega⟩
    let idxL : Fin B.len := ⟨B.len - 1, by omega⟩
    have hc_consec : ∀ (k : ℕ) (hk : k + 1 < B.len),
        c s(B.verts ⟨k, Nat.lt_of_succ_lt hk⟩, B.verts ⟨k + 1, hk⟩) = 1 := by
      intro k hk
      have : B.edge ⟨k, Nat.lt_of_succ_lt hk⟩ =
          s(B.verts ⟨k, Nat.lt_of_succ_lt hk⟩, B.verts ⟨k + 1, hk⟩) := by
        dsimp [SimpleCycle.edge, SimpleCycle.next]
        congr 2; ext; dsimp; exact Nat.mod_eq_of_lt hk
      rw [← this]; exact hcB _
    have hc_wrap : c s(B.verts idxL, B.verts idx0) = 1 := by
      have : B.edge idxL = s(B.verts idxL, B.verts idx0) := by
        dsimp [SimpleCycle.edge, SimpleCycle.next, idxL, idx0]
        congr 2; ext; dsimp
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [← this]; exact hcB idxL
    by_cases hp12 : partnerOf pc hEnd (B.verts idx1) (hvB_in_U idx1) ≠ B.verts idx2
    · -- Subcase 1: merge (idxL, idx0), then (idx1, idx2), then greedy on [3 .. B.len - 2]
      have hneL0 : B.verts idxL ≠ B.verts idx0 := fun h => by
        have := congrArg Fin.val (B.inj h); dsimp [idxL, idx0] at this; omega
      have hpL0 : partnerOf pc hEnd (B.verts idxL) (hvB_in_U idxL) ≠ B.verts idx0 := by
        intro hEq
        have := partnerOf_symm pc hEnd (hvB_in_U idxL) (hvB_in_U idx0) hEq
        exact h0_out idxL (by dsimp [idxL]; omega) this
      obtain ⟨pc₁, hEnd₁, hlen₁, hupd₁⟩ :=
        merge_endpoints pc hEnd (hvB_in_U idxL) (hvB_in_U idx0) hneL0 hpL0 hc_wrap
      have hv1_U₁ : B.verts idx1 ∈ (U.erase (B.verts idxL)).erase (B.verts idx0) := by
        refine mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx1, idx0] at this; omega,
          mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx1, idxL] at this; omega,
            hvB_in_U idx1⟩⟩
      have hv2_U₁ : B.verts idx2 ∈ (U.erase (B.verts idxL)).erase (B.verts idx0) := by
        refine mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx2, idx0] at this; omega,
          mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx2, idxL] at this; omega,
            hvB_in_U idx2⟩⟩
      have hp12' : partnerOf pc₁ hEnd₁ (B.verts idx1) hv1_U₁ ≠ B.verts idx2 := by
        rw [hupd₁ (B.verts idx1) hv1_U₁]
        split_ifs with h_a h_b
        · exact h0_out idx2 (by dsimp [idx2]; omega)
        · exfalso
          exact h0_out idx1 (by dsimp [idx1]; omega) h_b.symm
        · exact hp12
      have hne12 : B.verts idx1 ≠ B.verts idx2 := fun h => by
        have := congrArg Fin.val (B.inj h); dsimp [idx1, idx2] at this; omega
      obtain ⟨pc₂, hEnd₂, hlen₂, _⟩ :=
        merge_endpoints pc₁ hEnd₁ hv1_U₁ hv2_U₁ hne12 hp12' (hc_consec 1 (by omega))
      let L := cycleSublist B 3 (B.len - 4) (by omega)
      obtain ⟨hL_len, hL_nd, hL_cost, hL_mem⟩ := cycleSublist_props B hcB 3 (B.len - 4) (by omega)
      let U₂ := (((U.erase (B.verts idxL)).erase (B.verts idx0)).erase (B.verts idx1)).erase (B.verts idx2)
      have hL_sub : L.toFinset ⊆ U₂ := by
        intro z hz
        obtain ⟨k, hk_lo, hk_hi, rfl⟩ := hL_mem z (List.mem_toFinset.mp hz)
        have h2 : B.verts k ≠ B.verts idx2 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx2] at this; omega
        have h1 : B.verts k ≠ B.verts idx1 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx1] at this; omega
        have h0 : B.verts k ≠ B.verts idx0 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx0] at this; omega
        have hL : B.verts k ≠ B.verts idxL := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idxL] at this; omega
        exact mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, mem_erase.mpr ⟨hL, hvB_in_U k⟩⟩⟩⟩
      obtain ⟨pc', hEnd', hlen'⟩ := greedy_path_merge L hL_nd hL_cost hL_sub hEnd₂
      have hSubSdiff : U \ A.vertFinset ⊆ U₂ \ L.toFinset := by
        intro z hz
        rcases mem_sdiff.mp hz with ⟨hzU, hzNotA⟩
        have hnotB : ∀ idx : Fin B.len, z ≠ B.verts idx := fun idx h =>
          hzNotA (h ▸ hB_vert ▸ mem_image.mpr ⟨idx, mem_univ idx, rfl⟩)
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnotB idx2, mem_erase.mpr ⟨hnotB idx1,
          mem_erase.mpr ⟨hnotB idx0, mem_erase.mpr ⟨hnotB idxL, hzU⟩⟩⟩⟩, fun hzL => ?_⟩
        obtain ⟨k, _, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hzL)
        exact hnotB k rfl
      refine ⟨pc', hEnd'.mono hSubSdiff, ?_⟩
      rw [hL_len] at hlen'
      rw [← hB_len]
      omega
    · -- Subcase 2: partnerOf idx1 = idx2 => merge (idx0, idx1), then (idx2, idx3), then greedy on [4 .. B.len - 1]
      push Not at hp12
      have hne01 : B.verts idx0 ≠ B.verts idx1 := fun h => by
        have := congrArg Fin.val (B.inj h); dsimp [idx0, idx1] at this; omega
      obtain ⟨pc₁, hEnd₁, hlen₁, hupd₁⟩ :=
        merge_endpoints pc hEnd (hvB_in_U idx0) (hvB_in_U idx1) hne01
          (h0_out idx1 (by dsimp [idx1]; omega)) (hc_consec 0 (by omega))
      have hv2_U₁ : B.verts idx2 ∈ (U.erase (B.verts idx0)).erase (B.verts idx1) := by
        refine mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx2, idx1] at this; omega,
          mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx2, idx0] at this; omega,
            hvB_in_U idx2⟩⟩
      have hv3_U₁ : B.verts idx3 ∈ (U.erase (B.verts idx0)).erase (B.verts idx1) := by
        refine mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx3, idx1] at this; omega,
          mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx3, idx0] at this; omega,
            hvB_in_U idx3⟩⟩
      have hp23' : partnerOf pc₁ hEnd₁ (B.verts idx2) hv2_U₁ ≠ B.verts idx3 := by
        rw [hupd₁ (B.verts idx2) hv2_U₁]
        have hnot_p0 : B.verts idx2 ≠ partnerOf pc hEnd (B.verts idx0) (hvB_in_U idx0) :=
          fun h => h0_out idx2 (by dsimp [idx2]; omega) h.symm
        split_ifs with ha hb
        · exact absurd ha hnot_p0
        · exact h0_out idx3 (by dsimp [idx3]; omega)
        · exact absurd hp12.symm hb
      have hne23 : B.verts idx2 ≠ B.verts idx3 := fun h => by
        have := congrArg Fin.val (B.inj h); dsimp [idx2, idx3] at this; omega
      obtain ⟨pc₂, hEnd₂, hlen₂, _⟩ :=
        merge_endpoints pc₁ hEnd₁ hv2_U₁ hv3_U₁ hne23 hp23' (hc_consec 2 (by omega))
      let L := cycleSublist B 4 (B.len - 4) (by omega)
      obtain ⟨hL_len, hL_nd, hL_cost, hL_mem⟩ := cycleSublist_props B hcB 4 (B.len - 4) (by omega)
      let U₂ := (((U.erase (B.verts idx0)).erase (B.verts idx1)).erase (B.verts idx2)).erase (B.verts idx3)
      have hL_sub : L.toFinset ⊆ U₂ := by
        intro z hz
        obtain ⟨k, hk_lo, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hz)
        have h3 : B.verts k ≠ B.verts idx3 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx3] at this; omega
        have h2 : B.verts k ≠ B.verts idx2 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx2] at this; omega
        have h1 : B.verts k ≠ B.verts idx1 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx1] at this; omega
        have h0 : B.verts k ≠ B.verts idx0 := fun h => by have := congrArg Fin.val (B.inj h); dsimp [idx0] at this; omega
        exact mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hvB_in_U k⟩⟩⟩⟩
      obtain ⟨pc', hEnd', hlen'⟩ := greedy_path_merge L hL_nd hL_cost hL_sub hEnd₂
      have hSubSdiff : U \ A.vertFinset ⊆ U₂ \ L.toFinset := by
        intro z hz
        rcases mem_sdiff.mp hz with ⟨hzU, hzNotA⟩
        have hnotB : ∀ idx : Fin B.len, z ≠ B.verts idx := fun idx h =>
          hzNotA (h ▸ hB_vert ▸ mem_image.mpr ⟨idx, mem_univ idx, rfl⟩)
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnotB idx3, mem_erase.mpr ⟨hnotB idx2,
          mem_erase.mpr ⟨hnotB idx1, mem_erase.mpr ⟨hnotB idx0, hzU⟩⟩⟩⟩, fun hzL => ?_⟩
        obtain ⟨k, _, _, rfl⟩ := hL_mem z (List.mem_toFinset.mp hzL)
        exact hnotB k rfl
      refine ⟨pc', hEnd'.mono hSubSdiff, ?_⟩
      rw [hL_len] at hlen'
      rw [← hB_len]
      omega

end TruthMines.MetricTSPOneTwoGap
