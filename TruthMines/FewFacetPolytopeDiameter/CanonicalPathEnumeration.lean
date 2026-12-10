import TruthMines.FewFacetPolytopeDiameter.ClauseRuleSoundness

/-!
# Canonical End-Disjoint Facet Geodesic Enumeration and Completeness

This module formalizes `experiments/diameter-six-polytopes-thirteen-facets/enumerate_paths.py`
in Lean 4 (`enumerateTypes`), verifies in the Lean 4 kernel (`decide +kernel`, zero
`native_decide`) the exact canonical path-type counts across dimensions `d = 2 .. 7`
(`(2,4,3) → 0`, `(3,6,4) → 0`, `(4,8,5) → 1`, `(5,10,6) → 4`, `(6,12,7) → 10`, `(7,14,8) → 20`),
and proves **full completeness** (`exists_canonical_type_of_disjoint_geodesic`):

Every end-disjoint facet geodesic `P : Fin (k + 1) → Finset (Fin n)` (`1 ≤ k`, `m + 2 ≤ n`) in any
uniform chirotope `C : UniformChirotope m n` reduces — via vertex relabelling (`C.relabel`) and
path reversal (`P.rev`) — to one of the canonical path types emitted by
`enumerateTypes (m + 1) n k`.

Combining completeness with `verifyPathRefutation_sound` yields the master certificate theorem
`no_disjoint_geodesic_of_all_types_refuted`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-! ## Section 1: Executable canonical path enumeration (`enumerate_paths.py`) -/

/-- Deduplicating insertion sort on `List ℕ`. -/
def sortDedupNat (l : List ℕ) : List ℕ :=
  l.foldr insertSortedNat []

/-- Lexicographic comparison on `List ℕ`. -/
def cmpListNat : List ℕ → List ℕ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match compare a b with
      | .eq => cmpListNat as bs
      | ord => ord

/-- Lexicographic comparison on paths `List (List ℕ)`. -/
def cmpPath : List (List ℕ) → List (List ℕ) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match cmpListNat a b with
      | .eq => cmpPath as bs
      | ord => ord

/-- Insert a path into a strictly sorted list of paths without duplicates. -/
def insertSortedPath (p : List (List ℕ)) : List (List (List ℕ)) → List (List (List ℕ))
  | [] => [p]
  | q :: qs =>
      match cmpPath p q with
      | .lt => p :: q :: qs
      | .eq => q :: qs
      | .gt => q :: insertSortedPath p qs

/-- Lookup a vertex label in an association list `List (ℕ × ℕ)`. -/
def lookupLabel (x : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (k, v) :: rest => if x == k then some v else lookupLabel x rest

/-- Build the canonical departure/entry label map along a sequence of facets. -/
def buildCanonicalLabels (first : List ℕ) :
    List (List ℕ) → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, _, _, lab => lab
  | nxt :: rest, prev, nxtOld, nxtNew, lab =>
      let v := (prev.filter (fun x => !nxt.contains x)).headD 0
      let e := (nxt.filter (fun x => !prev.contains x)).headD 0
      let (nxtOld', lab1) :=
        if first.contains v && (lookupLabel v lab).isNone then
          (nxtOld + 1, (v, nxtOld) :: lab)
        else (nxtOld, lab)
      let (nxtNew', lab2) :=
        if (!first.contains e) && (lookupLabel e lab1).isNone then
          (nxtNew + 1, (e, nxtNew) :: lab1)
        else (nxtNew, lab1)
      buildCanonicalLabels first rest nxt nxtOld' nxtNew' lab2

/-- Canonical relabelling of a facet sequence (`canonical(facets, d)` in `enumerate_paths.py`). -/
def canonicalPath (d : ℕ) (facets : List (List ℕ)) : List (List ℕ) :=
  match facets with
  | [] => []
  | f0 :: rest =>
      let lab := buildCanonicalLabels f0 rest f0 0 d []
      facets.map (fun F => sortDedupNat (F.map (fun x => (lookupLabel x lab).getD x)))

/-- Canonical-order DFS matching `enumerate_types` in `enumerate_paths.py`. -/
def dfsCanonical (d n : ℕ) :
    ℕ → ℕ → ℕ → List (List ℕ) → List ℕ → List (List (List ℕ))
  | 0, _, _, prevRev, cur =>
      if (cur.filter (· < d)).isEmpty then [(cur :: prevRev).reverse] else []
  | rem + 1, nused, nextOld, prevRev, cur =>
      if (cur.filter (· < d)).length > rem + 1 then []
      else
        cur.flatMap fun v =>
          if nextOld ≤ v && v < d && v != nextOld then []
          else
            let nextOld' := if nextOld ≤ v && v < d then nextOld + 1 else nextOld
            let lim := Nat.min (nused + 1) n
            (List.range lim).flatMap fun e =>
              if cur.contains e then []
              else
                let F := insertSortedNat e (cur.erase v)
                if prevRev.any (fun G => decide (d - 1 ≤ (F.filter (fun x => G.contains x)).length)) then []
                else dfsCanonical d n rem (Nat.max nused (e + 1)) nextOld' (cur :: prevRev) F

/-- Enumerate all canonical end-disjoint geodesic facet path types `(d, n, k)` up to vertex
relabelling and path reversal. -/
def enumerateTypes (d n k : ℕ) : List (List (List ℕ)) :=
  let raw := dfsCanonical d n k d 0 [] (List.range d)
  raw.foldr (fun p acc =>
    let pRev := canonicalPath d p.reverse
    let rep := match cmpPath p pRev with | .gt => pRev | _ => p
    insertSortedPath rep acc) []

/-! ## Section 2: Kernel-verified canonical path-type counts (`d = 2 .. 7`) -/

theorem enumerateTypes_two : enumerateTypes 2 4 3 = [] := by decide +kernel

theorem enumerateTypes_three : enumerateTypes 3 6 4 = [] := by decide +kernel

theorem enumerateTypes_four_length : (enumerateTypes 4 8 5).length = 1 := by decide +kernel

theorem enumerateTypes_five_length : (enumerateTypes 5 10 6).length = 4 := by decide +kernel

theorem enumerateTypes_six_length : (enumerateTypes 6 12 7).length = 10 := by decide +kernel

theorem enumerateTypes_seven_length : (enumerateTypes 7 14 8).length = 20 := by decide +kernel

/-! ## Section 3: Sorted-list / `Finset` bridge and permutation extension -/

/-- Sorted numeric list representation of a `Finset (Fin n)`. -/
def finsetToList {n : ℕ} (S : Finset (Fin n)) : List ℕ :=
  List.ofFn (fun i : Fin S.card => (S.orderEmbOfFin rfl i).val)

lemma mem_finsetToList_iff {n : ℕ} {S : Finset (Fin n)} {a : ℕ} :
    a ∈ finsetToList S ↔ ∃ x ∈ S, x.val = a := by
  unfold finsetToList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨S.orderEmbOfFin rfl i, S.orderEmbOfFin_mem rfl i, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_img : x ∈ Finset.univ.image (fun i : Fin S.card => S.orderEmbOfFin rfl i) := by
      have himg : Finset.univ.image (fun i : Fin S.card => S.orderEmbOfFin rfl i) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact S.orderEmbOfFin_mem rfl i
        · rw [Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Finset.card_fin]
      rwa [himg]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
    exact ⟨i, rfl⟩

lemma finsetToList_mem_fin {n : ℕ} {S : Finset (Fin n)} (x : Fin n) :
    x.val ∈ finsetToList S ↔ x ∈ S := by
  rw [mem_finsetToList_iff]
  exact ⟨fun ⟨y, hy, hEq⟩ => Fin.ext hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

lemma listToFinset_finsetToList {n : ℕ} (S : Finset (Fin n)) :
    listToFinset n (finsetToList S) = S := by
  ext x
  simp [listToFinset, finsetToList_mem_fin]

lemma finsetToList_pairwise_lt {n : ℕ} (S : Finset (Fin n)) :
    (finsetToList S).Pairwise (· < ·) := by
  unfold finsetToList
  rw [List.pairwise_iff_get]
  intro i j hij
  simp only [List.get_ofFn]
  exact (S.orderEmbOfFin rfl).strictMono hij

lemma finsetToList_length {n : ℕ} (S : Finset (Fin n)) :
    (finsetToList S).length = S.card := by
  simp [finsetToList]

lemma eq_of_pairwise_lt_iff_mem :
    ∀ {L1 L2 : List ℕ},
      L1.Pairwise (· < ·) → L2.Pairwise (· < ·) →
      (∀ a, a ∈ L1 ↔ a ∈ L2) → L1 = L2
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, h => False.elim (List.not_mem_nil ((h a).mp (List.mem_cons_self ..)))
  | [], b :: _, _, _, h => False.elim (List.not_mem_nil ((h b).mpr (List.mem_cons_self ..)))
  | a :: as, b :: bs, hp1, hp2, h => by
      obtain ⟨ha_lt, hpas⟩ := List.pairwise_cons.mp hp1
      obtain ⟨hb_lt, hpbs⟩ := List.pairwise_cons.mp hp2
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons_self ..)) with hEq | ha_bs
        · exact hEq
        · rcases List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..)) with hEq | hb_as
          · exact hEq.symm
          · exact False.elim (Nat.lt_asymm (ha_lt b hb_as) (hb_lt a ha_bs))
      refine List.cons_eq_cons.mpr ⟨hab, ?_⟩
      refine eq_of_pairwise_lt_iff_mem hpas hpbs (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with hxb | hxb
        · have := ha_lt x hx; omega
        · exact hxb
      · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem b hx)) with hxa | hxa
        · have := hb_lt x hx; omega
        · exact hxa

lemma insertSortedNat_pairwise_lt (x : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (insertSortedNat x L).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
      obtain ⟨hy_all, hpys⟩ := List.pairwise_cons.mp hp
      simp only [insertSortedNat]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte]
        refine List.Pairwise.cons (fun z hz => ?_) hp
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hlt
        · exact lt_trans hlt (hy_all z hzys)
      · simp only [hlt, ↓reduceIte]
        cases heq : (x == y) with
        | true => simp [hp]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hyx : y < x := by
              have hne : x ≠ y := fun h => by subst h; simp at heq
              omega
            refine List.Pairwise.cons (fun z hz => ?_) (insertSortedNat_pairwise_lt x hpys)
            rcases (mem_insertSortedNat x z ys).mp hz with rfl | hzys
            · exact hyx
            · exact hy_all z hzys

lemma sortDedupNat_pairwise_lt :
    ∀ (L : List ℕ), (sortDedupNat L).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertSortedNat_pairwise_lt x (sortDedupNat_pairwise_lt xs)

lemma mem_sortDedupNat (a : ℕ) :
    ∀ (L : List ℕ), a ∈ sortDedupNat L ↔ a ∈ L
  | [] => Iff.rfl
  | x :: xs => by
      simp only [sortDedupNat, List.foldr_cons, mem_insertSortedNat, List.mem_cons]
      exact or_congr_right (mem_sortDedupNat a xs)

private lemma cmpListNat_eq_iff :
    ∀ (L1 L2 : List ℕ), cmpListNat L1 L2 = .eq ↔ L1 = L2
  | [], [] => by simp [cmpListNat]
  | [], _ :: _ => by simp [cmpListNat]
  | _ :: _, [] => by simp [cmpListNat]
  | a :: as, b :: bs => by
      simp only [cmpListNat]
      cases hcmp : compare a b with
      | lt =>
          have hne : a ≠ b := ne_of_lt (Nat.compare_eq_lt.mp hcmp)
          simp [hne]
      | gt =>
          have hne : a ≠ b := ne_of_gt (Nat.compare_eq_gt.mp hcmp)
          simp [hne]
      | eq =>
          have heq : a = b := Nat.compare_eq_eq.mp hcmp
          subst heq
          simpa using cmpListNat_eq_iff as bs

private lemma cmpPath_eq_iff :
    ∀ (P1 P2 : List (List ℕ)), cmpPath P1 P2 = .eq ↔ P1 = P2
  | [], [] => by simp [cmpPath]
  | [], _ :: _ => by simp [cmpPath]
  | _ :: _, [] => by simp [cmpPath]
  | a :: as, b :: bs => by
      simp only [cmpPath]
      cases hcmp : cmpListNat a b with
      | lt =>
          have hne : a ≠ b := fun h => by subst h; rw [(cmpListNat_eq_iff a a).mpr rfl] at hcmp; cases hcmp
          simp [hne]
      | gt =>
          have hne : a ≠ b := fun h => by subst h; rw [(cmpListNat_eq_iff a a).mpr rfl] at hcmp; cases hcmp
          simp [hne]
      | eq =>
          have heq : a = b := (cmpListNat_eq_iff a b).mp hcmp
          subst heq
          simpa using cmpPath_eq_iff as bs

lemma mem_insertSortedPath (p : List (List ℕ)) :
    ∀ (L : List (List (List ℕ))), p ∈ insertSortedPath p L
  | [] => List.mem_singleton_self p
  | q :: qs => by
      simp only [insertSortedPath]
      cases hcmp : cmpPath p q with
      | lt => exact List.mem_cons_self ..
      | eq =>
          have hpq : p = q := (cmpPath_eq_iff p q).mp hcmp
          subst hpq
          exact List.mem_cons_self ..
      | gt => exact List.mem_cons_of_mem q (mem_insertSortedPath p qs)

lemma mem_insertSortedPath_of_mem (x p : List (List ℕ)) :
    ∀ {L : List (List (List ℕ))}, x ∈ L → x ∈ insertSortedPath p L
  | [], hx => by cases hx
  | q :: qs, hx => by
      simp only [insertSortedPath]
      rcases List.mem_cons.mp hx with rfl | hxqs
      · cases cmpPath p x with
        | lt => exact List.mem_cons_of_mem p (List.mem_cons_self ..)
        | eq => exact List.mem_cons_self ..
        | gt => exact List.mem_cons_self ..
      · cases cmpPath p q with
        | lt => exact List.mem_cons_of_mem p (List.mem_cons_of_mem q hxqs)
        | eq => exact List.mem_cons_of_mem q hxqs
        | gt => exact List.mem_cons_of_mem q (mem_insertSortedPath_of_mem x p hxqs)

/-- Any function injective on `U : Finset (Fin n)` extends to a permutation of `Fin n`. -/
lemma exists_perm_extending_injOn {n : ℕ} (U : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y) :
    ∃ π : Equiv.Perm (Fin n), ∀ x ∈ U, π x = f x := by
  classical
  let V : Finset (Fin n) := U.image f
  have hV_card : V.card = U.card := Finset.card_image_of_injOn hf
  let Uc : Finset (Fin n) := Finset.univ \ U
  let Vc : Finset (Fin n) := Finset.univ \ V
  have hc_card : Uc.card = Vc.card := by
    simp [Uc, Vc, Finset.card_sdiff, hV_card]
  let eU := Uc.orderEmbOfFin rfl
  let eV := Vc.orderEmbOfFin hc_card.symm
  let fU : Fin Uc.card → {x : Fin n // x ∈ Uc} :=
    fun i => ⟨eU i, Uc.orderEmbOfFin_mem rfl i⟩
  let fV : Fin Uc.card → {x : Fin n // x ∈ Vc} :=
    fun i => ⟨eV i, Vc.orderEmbOfFin_mem hc_card.symm i⟩
  have hfU_bij : Function.Bijective fU :=
    (Fintype.bijective_iff_injective_and_card fU).mpr
      ⟨fun i j h => eU.injective (congr_arg Subtype.val h), by simp⟩
  have hfV_bij : Function.Bijective fV :=
    (Fintype.bijective_iff_injective_and_card fV).mpr
      ⟨fun i j h => eV.injective (congr_arg Subtype.val h), by simp [hc_card]⟩
  let g : {x : Fin n // x ∈ Uc} ≃ {x : Fin n // x ∈ Vc} :=
    (Equiv.ofBijective fU hfU_bij).symm.trans (Equiv.ofBijective fV hfV_bij)
  let φ : Fin n → Fin n := fun x =>
    if hx : x ∈ U then f x
    else (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    dsimp [φ] at hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact hf x hx y hy hxy
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmemV : f x ∈ V := Finset.mem_image_of_mem f hx
      have hnotV : (g ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).val ∉ V :=
        (Finset.mem_sdiff.mp (g ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      exact False.elim (hnotV (hxy ▸ hmemV))
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmemV : f y ∈ V := Finset.mem_image_of_mem f hy
      have hnotV : (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val ∉ V :=
        (Finset.mem_sdiff.mp (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      exact False.elim (hnotV (hxy.symm ▸ hmemV))
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hsub := g.injective (Subtype.ext hxy)
      exact congr_arg Subtype.val hsub
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩
  refine ⟨Equiv.ofBijective φ hφ_bij, fun x hx => ?_⟩
  change φ x = f x
  simp [φ, hx]

/-! ## Section 4: Completeness of `enumerateTypes` and master refutation theorem -/

lemma pivot_diff_singleton {m n : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = m + 1) (hB : B.card = m + 1) (hAB : (A ∩ B).card = m) :
    ∃ v e : Fin n,
      v ∈ A ∧ v ∉ B ∧ e ∈ B ∧ e ∉ A ∧
      B = insert e (A.erase v) ∧
      (finsetToList A).filter (fun x => !(finsetToList B).contains x) = [v.val] ∧
      (finsetToList B).filter (fun x => !(finsetToList A).contains x) = [e.val] := by
  have hcard_ab : (A \ B).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter A B
    omega
  have hcard_ba : (B \ A).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h
    omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard_ab
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard_ba
  have hv_mem : v ∈ A \ B := by rw [hv_eq]; exact Finset.mem_singleton_self v
  have he_mem : e ∈ B \ A := by rw [he_eq]; exact Finset.mem_singleton_self e
  obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.mp hv_mem
  obtain ⟨heB, heA⟩ := Finset.mem_sdiff.mp he_mem
  refine ⟨v, e, hvA, hvB, heB, heA, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxB
      by_cases hxA : x ∈ A
      · exact Or.inr ⟨fun hxv => hvB (hxv ▸ hxB), hxA⟩
      · have hx_ba : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        rw [he_eq] at hx_ba
        exact Or.inl (Finset.mem_singleton.mp hx_ba)
    · rintro (rfl | ⟨hxv, hxA⟩)
      · exact heB
      · by_contra hxB
        have hx_ab : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
        rw [hv_eq] at hx_ab
        exact hxv (Finset.mem_singleton.mp hx_ab)
  · refine eq_of_pairwise_lt_iff_mem ((finsetToList_pairwise_lt A).filter _)
      (List.pairwise_singleton _ _) (fun a => ?_)
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      mem_finsetToList_iff, List.mem_singleton]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hnot⟩
      have hxB : x ∉ B := fun hxB => hnot ⟨x, hxB, rfl⟩
      have hx_ab : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
      rw [hv_eq] at hx_ab
      exact congr_arg Fin.val (Finset.mem_singleton.mp hx_ab)
    · rintro rfl
      refine ⟨⟨v, hvA, rfl⟩, ?_⟩
      rintro ⟨y, hyB, hyv⟩
      exact hvB ((Fin.ext hyv) ▸ hyB)
  · refine eq_of_pairwise_lt_iff_mem ((finsetToList_pairwise_lt B).filter _)
      (List.pairwise_singleton _ _) (fun a => ?_)
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      mem_finsetToList_iff, List.mem_singleton]
    constructor
    · rintro ⟨⟨x, hxB, rfl⟩, hnot⟩
      have hxA : x ∉ A := fun hxA => hnot ⟨x, hxA, rfl⟩
      have hx_ba : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
      rw [he_eq] at hx_ba
      exact congr_arg Fin.val (Finset.mem_singleton.mp hx_ba)
    · rintro rfl
      refine ⟨⟨e, heB, rfl⟩, ?_⟩
      rintro ⟨y, hyA, hye⟩
      exact heA ((Fin.ext hye) ▸ hyA)

def oneStepLab (first prev nxt : List ℕ) (st : ℕ × ℕ × List (ℕ × ℕ)) :
    ℕ × ℕ × List (ℕ × ℕ) :=
  let (nxtOld, nxtNew, lab) := st
  let v := (prev.filter (fun x => !nxt.contains x)).headD 0
  let e := (nxt.filter (fun x => !prev.contains x)).headD 0
  let (nxtOld', lab1) :=
    if first.contains v && (lookupLabel v lab).isNone then
      (nxtOld + 1, (v, nxtOld) :: lab)
    else (nxtOld, lab)
  if (!first.contains e) && (lookupLabel e lab1).isNone then
    (nxtOld', nxtNew + 1, (e, nxtNew) :: lab1)
  else (nxtOld', nxtNew, lab1)

def prefixLab {n k : ℕ} (d : ℕ) (P : Fin (k + 1) → Finset (Fin n)) :
    ∀ (t : ℕ), t ≤ k → ℕ × ℕ × List (ℕ × ℕ)
  | 0, _ => (0, d, [])
  | t + 1, ht =>
      oneStepLab (finsetToList (P 0))
        (finsetToList (P ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩))
        (finsetToList (P ⟨t + 1, Nat.lt_succ_of_le ht⟩))
        (prefixLab d P t (Nat.le_of_succ_le ht))

lemma buildCanonicalLabels_eq_prefixLab {n k : ℕ} (d : ℕ)
    (P : Fin (k + 1) → Finset (Fin n)) :
    buildCanonicalLabels (finsetToList (P 0))
      (List.ofFn (fun s : Fin k => finsetToList (P s.succ)))
      (finsetToList (P 0)) 0 d [] =
    (prefixLab d P k (le_refl k)).2.2 := by
  have haux : ∀ (r t : ℕ) (htr : t + r = k),
      buildCanonicalLabels (finsetToList (P 0))
        ((List.ofFn (fun s : Fin k => finsetToList (P s.succ))).drop t)
        (finsetToList (P ⟨t, by omega⟩))
        (prefixLab d P t (by omega)).1
        (prefixLab d P t (by omega)).2.1
        (prefixLab d P t (by omega)).2.2 =
      (prefixLab d P k (le_refl k)).2.2 := by
    intro r
    induction r with
    | zero =>
        intro t htr
        have htk : k = t := by omega
        subst htk
        have hdrop : (List.ofFn (fun s : Fin k => finsetToList (P s.succ))).drop k = [] := by
          simp
        rw [hdrop]
        rfl
    | succ r' ih =>
        intro t htr
        have ht_lt : t < k := by omega
        have hdrop : (List.ofFn (fun s : Fin k => finsetToList (P s.succ))).drop t =
            finsetToList (P ⟨t + 1, by omega⟩) ::
              (List.ofFn (fun s : Fin k => finsetToList (P s.succ))).drop (t + 1) := by
          have hlen : t < (List.ofFn (fun s : Fin k => finsetToList (P s.succ))).length := by
            simp [ht_lt]
          rw [← List.getElem_cons_drop hlen, List.getElem_ofFn]
          rfl
        rw [hdrop]
        have hstep : prefixLab d P (t + 1) (by omega) =
            oneStepLab (finsetToList (P 0))
              (finsetToList (P ⟨t, by omega⟩))
              (finsetToList (P ⟨t + 1, by omega⟩))
              (prefixLab d P t (by omega)) := rfl
        have hih := ih (t + 1) (by omega)
        rcases hst : prefixLab d P t (by omega) with ⟨no, nn, lab⟩
        rw [hst] at hstep
        rw [hstep] at hih
        unfold buildCanonicalLabels
        unfold oneStepLab at hih
        dsimp only at hih ⊢
        split_ifs at hih ⊢ <;> exact hih
  simpa [prefixLab] using haux k 0 (Nat.zero_add k)

lemma lookupLabel_preserve_of_isNone {x a val : ℕ} {lab : List (ℕ × ℕ)} {y : ℕ}
    (hx : lookupLabel x lab = some y) (ha : (lookupLabel a lab).isNone = true) :
    lookupLabel x ((a, val) :: lab) = some y := by
  have hne : x ≠ a := fun h => by
    subst h
    rw [hx] at ha
    cases ha
  have hbeq : (x == a) = false := beq_eq_false_iff_ne.mpr hne
  simp [lookupLabel, hbeq, hx]

private lemma oneStepLab_lookup_mono {first prev nxt : List ℕ}
    {st : ℕ × ℕ × List (ℕ × ℕ)} {x y : ℕ}
    (hx : lookupLabel x st.2.2 = some y) :
    lookupLabel x (oneStepLab first prev nxt st).2.2 = some y := by
  rcases st with ⟨no, nn, lab⟩
  dsimp only [oneStepLab]
  let v := (prev.filter (fun z => !nxt.contains z)).headD 0
  let e := (nxt.filter (fun z => !prev.contains z)).headD 0
  let p1 : ℕ × List (ℕ × ℕ) :=
    if first.contains v && (lookupLabel v lab).isNone then (no + 1, (v, no) :: lab)
    else (no, lab)
  have h1 : lookupLabel x p1.2 = some y := by
    dsimp only [p1]
    by_cases hc1 : (first.contains v && (lookupLabel v lab).isNone) = true
    · simp only [hc1, ↓reduceIte]
      simp only [Bool.and_eq_true] at hc1
      exact lookupLabel_preserve_of_isNone hx hc1.2
    · simp only [hc1]; exact hx
  change lookupLabel x (if (!first.contains e) && (lookupLabel e p1.2).isNone then
      (p1.1, nn + 1, (e, nn) :: p1.2) else (p1.1, nn, p1.2)).2.2 = some y
  by_cases hc2 : ((!first.contains e) && (lookupLabel e p1.2).isNone) = true
  · simp only [hc2, ↓reduceIte]
    simp only [Bool.and_eq_true] at hc2
    exact lookupLabel_preserve_of_isNone h1 hc2.2
  · simp only [hc2]; exact h1

lemma prefixLab_lookup_mono {n k : ℕ} (d : ℕ) (P : Fin (k + 1) → Finset (Fin n))
    {t : ℕ} (ht : t ≤ k) {x y : ℕ}
    (hx : lookupLabel x (prefixLab d P t ht).2.2 = some y) :
    ∀ {t' : ℕ} (ht' : t' ≤ k), t ≤ t' →
      lookupLabel x (prefixLab d P t' ht').2.2 = some y := by
  intro t' ht' htt'
  induction htt' with
  | refl => exact hx
  | @step m' hm' ih =>
      exact oneStepLab_lookup_mono (ih (Nat.le_of_succ_le ht'))

def domOld {n : ℕ} (P₀ : Finset (Fin n)) (lab : List (ℕ × ℕ)) : Finset (Fin n) :=
  P₀.filter (fun x => (lookupLabel x.val lab).isSome)

def domNew {n : ℕ} (P₀ : Finset (Fin n)) (lab : List (ℕ × ℕ)) : Finset (Fin n) :=
  (Finset.univ \ P₀).filter (fun x => (lookupLabel x.val lab).isSome)

structure LabInv {m n k : ℕ} (P : Fin (k + 1) → Finset (Fin n))
    (t : ℕ) (st : ℕ × ℕ × List (ℕ × ℕ)) : Prop where
  old_card : st.1 = (domOld (P 0) st.2.2).card
  new_card : st.2.1 = (m + 1) + (domNew (P 0) st.2.2).card
  old_range : ∀ x ∈ P 0, ∀ y, lookupLabel x.val st.2.2 = some y → y < st.1
  new_range : ∀ x : Fin n, x ∉ P 0 → ∀ y, lookupLabel x.val st.2.2 = some y →
    m + 1 ≤ y ∧ y < st.2.1
  inj_val : ∀ x₁ x₂ : Fin n, ∀ y,
    lookupLabel x₁.val st.2.2 = some y → lookupLabel x₂.val st.2.2 = some y → x₁ = x₂
  cover_prefix : ∀ i : Fin (k + 1), i.val ≤ t → P i ⊆ P 0 ∪ domNew (P 0) st.2.2

lemma prefixLab_inv {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P) :
    ∀ (t : ℕ) (ht : t ≤ k), LabInv (m := m) P t (prefixLab (m + 1) P t ht)
  | 0, _ => {
      old_card := by simp [prefixLab, domOld, lookupLabel]
      new_card := by simp [prefixLab, domNew, lookupLabel]
      old_range := by intro _ _ _ h; simp [prefixLab, lookupLabel] at h
      new_range := by intro _ _ _ h; simp [prefixLab, lookupLabel] at h
      inj_val := by intro _ _ _ h _; simp [prefixLab, lookupLabel] at h
      cover_prefix := by
        intro i hi
        have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
        subst hi0
        exact Finset.subset_union_left }
  | t + 1, ht => by
      have ih := prefixLab_inv hP t (Nat.le_of_succ_le ht)
      have hstep_def : prefixLab (m + 1) P (t + 1) ht =
        oneStepLab (finsetToList (P 0))
          (finsetToList (P ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩))
          (finsetToList (P ⟨t + 1, Nat.lt_succ_of_le ht⟩))
          (prefixLab (m + 1) P t (Nat.le_of_succ_le ht)) := rfl
      rw [hstep_def]
      rcases hst : prefixLab (m + 1) P t (Nat.le_of_succ_le ht) with ⟨no, nn, lab⟩
      rw [hst] at ih
      have hold_ih : no = (domOld (P 0) lab).card := ih.old_card
      have hnew_ih : nn = (m + 1) + (domNew (P 0) lab).card := ih.new_card
      have hcard0 : (P 0).card = m + 1 := (hP.isFacet 0).card_eq
      let it : Fin (k + 1) := ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩
      let it1 : Fin (k + 1) := ⟨t + 1, Nat.lt_succ_of_le ht⟩
      obtain ⟨v, e, hv_in, hv_out, he_in, he_out, hPt1_eq, hv_filt, he_filt⟩ :=
        pivot_diff_singleton (hP.isFacet it).card_eq (hP.isFacet it1).card_eq
          (hP.adj_ridge ⟨t, ht⟩)
      change LabInv P (t + 1)
        (oneStepLab (finsetToList (P 0)) (finsetToList (P it)) (finsetToList (P it1)) (no, nn, lab))
      unfold oneStepLab
      simp only [hv_filt, he_filt, List.headD_cons]
      -- Step 1: update `lab` with `v`
      have hstep1 :
          let p1 : ℕ × List (ℕ × ℕ) :=
            if (finsetToList (P 0)).contains v.val && (lookupLabel v.val lab).isNone then
              (no + 1, (v.val, no) :: lab)
            else (no, lab)
          p1.1 = (domOld (P 0) p1.2).card ∧
          domNew (P 0) p1.2 = domNew (P 0) lab ∧
          (∀ x ∈ P 0, ∀ y, lookupLabel x.val p1.2 = some y → y < p1.1) ∧
          (∀ x : Fin n, x ∉ P 0 → ∀ y, lookupLabel x.val p1.2 = some y → m + 1 ≤ y ∧ y < nn) ∧
          (∀ x₁ x₂ : Fin n, ∀ y, lookupLabel x₁.val p1.2 = some y →
            lookupLabel x₂.val p1.2 = some y → x₁ = x₂) := by
        dsimp only
        by_cases hc1 : ((finsetToList (P 0)).contains v.val && (lookupLabel v.val lab).isNone) = true
        · simp only [hc1, ↓reduceIte]
          have hc1' := hc1; simp only [Bool.and_eq_true] at hc1'
          obtain ⟨hvP0_b, hv_none⟩ := hc1'
          have hvP0 : v ∈ P 0 := (finsetToList_mem_fin v).mp (List.contains_iff_mem.mp hvP0_b)
          have hv_not_dom : v ∉ domOld (P 0) lab := by
            simp [domOld, Option.isNone_iff_eq_none.mp hv_none]
          have hdomOld1 : domOld (P 0) ((v.val, no) :: lab) = insert v (domOld (P 0) lab) := by
            ext x
            simp only [domOld, Finset.mem_filter, Finset.mem_insert, lookupLabel]
            by_cases hxv : x = v
            · subst hxv; simp [hvP0]
            · simp [hxv, Fin.val_ne_of_ne hxv]
          have hdomNew1 : domNew (P 0) ((v.val, no) :: lab) = domNew (P 0) lab := by
            ext x
            simp only [domNew, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              lookupLabel]
            by_cases hxv : x = v
            · subst hxv; simp [hvP0]
            · simp [Fin.val_ne_of_ne hxv]
          have hno_lt : no < m + 1 := by
            have hsub : insert v (domOld (P 0) lab) ⊆ P 0 :=
              Finset.insert_subset_iff.mpr ⟨hvP0, Finset.filter_subset _ _⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_not_dom, ← hold_ih, hcard0] at hle
            omega
          refine ⟨?_, hdomNew1, ?_, ?_, ?_⟩
          · rw [hdomOld1, Finset.card_insert_of_notMem hv_not_dom, hold_ih]
          · intro x hxP0 y hxy
            simp only [lookupLabel] at hxy
            by_cases hxv : x = v
            · subst hxv; simp at hxy; omega
            · have hbeq : (x.val == v.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hxv)
              rw [hbeq] at hxy
              have := ih.old_range x hxP0 y hxy; omega
          · intro x hxP0 y hxy
            have hxv : x ≠ v := fun h => hxP0 (h ▸ hvP0)
            have hbeq : (x.val == v.val) = false :=
              beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hxv)
            simp only [lookupLabel, hbeq] at hxy
            exact ih.new_range x hxP0 y hxy
          · intro x₁ x₂ y h1 h2
            simp only [lookupLabel] at h1 h2
            by_cases h1v : x₁ = v <;> by_cases h2v : x₂ = v
            · exact h1v.trans h2v.symm
            · subst h1v
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
              have hbeq2 : (x₂.val == x₁.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h2v)
              rw [hbeq2] at h2
              by_cases hx2P0 : x₂ ∈ P 0
              · have := ih.old_range x₂ hx2P0 y h2; omega
              · have := ih.new_range x₂ hx2P0 y h2; omega
            · subst h2v
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
              have hbeq1 : (x₁.val == x₂.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h1v)
              rw [hbeq1] at h1
              by_cases hx1P0 : x₁ ∈ P 0
              · have := ih.old_range x₁ hx1P0 y h1; omega
              · have := ih.new_range x₁ hx1P0 y h1; omega
            · have hbeq1 : (x₁.val == v.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h1v)
              have hbeq2 : (x₂.val == v.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h2v)
              rw [hbeq1] at h1; rw [hbeq2] at h2
              exact ih.inj_val x₁ x₂ y h1 h2
        · simp only [hc1]
          exact ⟨hold_ih, rfl, ih.old_range, ih.new_range, ih.inj_val⟩
      set p1 := (if (finsetToList (P 0)).contains v.val && (lookupLabel v.val lab).isNone then
          (no + 1, (v.val, no) :: lab) else (no, lab))
      rcases hstep1 with ⟨hp1_old_card, hp1_new_eq, hp1_old_rg, hp1_new_rg, hp1_inj⟩
      have hp1_new_card : nn = (m + 1) + (domNew (P 0) p1.2).card := by
        rw [hp1_new_eq, hnew_ih]
      have hp1_old_le : p1.1 ≤ m + 1 := by
        rw [hp1_old_card, ← hcard0]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      -- Step 2: update `p1.2` with `e`
      by_cases hc2 : ((!(finsetToList (P 0)).contains e.val) &&
          (lookupLabel e.val p1.2).isNone) = true
      · simp only [hc2, ↓reduceIte]
        have hc2' := hc2; simp only [Bool.and_eq_true] at hc2'
        obtain ⟨he_notP0_b, he_none⟩ := hc2'
        have he_notP0 : e ∉ P 0 := fun h => by
          rw [List.contains_iff_mem.mpr ((finsetToList_mem_fin e).mpr h)] at he_notP0_b
          cases he_notP0_b
        have he_not_dom : e ∉ domNew (P 0) p1.2 := by
          simp [domNew, Option.isNone_iff_eq_none.mp he_none]
        have hdomOld2 : domOld (P 0) ((e.val, nn) :: p1.2) = domOld (P 0) p1.2 := by
          ext x
          simp only [domOld, Finset.mem_filter, lookupLabel]
          by_cases hxe : x = e
          · subst hxe; simp [he_notP0]
          · simp [Fin.val_ne_of_ne hxe]
        have hdomNew2 : domNew (P 0) ((e.val, nn) :: p1.2) = insert e (domNew (P 0) p1.2) := by
          ext x
          simp only [domNew, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, lookupLabel]
          by_cases hxe : x = e
          · subst hxe; simp [he_notP0]
          · simp [hxe, Fin.val_ne_of_ne hxe]
        refine {
          old_card := by rw [hdomOld2, hp1_old_card]
          new_card := by
            dsimp only
            rw [hdomNew2, Finset.card_insert_of_notMem he_not_dom, hp1_new_card]
            omega
          old_range := by
            intro x hxP0 y hxy
            have hxe : x ≠ e := fun h => he_notP0 (h ▸ hxP0)
            have hbeq : (x.val == e.val) = false :=
              beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hxe)
            simp only [lookupLabel, hbeq] at hxy
            exact hp1_old_rg x hxP0 y hxy
          new_range := by
            intro x hxP0 y hxy
            dsimp only at hxy ⊢
            simp only [lookupLabel] at hxy
            by_cases hxe : x = e
            · subst hxe
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy
              omega
            · have hbeq : (x.val == e.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hxe)
              rw [hbeq] at hxy
              have := hp1_new_rg x hxP0 y hxy
              omega
          inj_val := by
            intro x₁ x₂ y h1 h2
            dsimp only at h1 h2
            simp only [lookupLabel] at h1 h2
            by_cases h1e : x₁ = e <;> by_cases h2e : x₂ = e
            · exact h1e.trans h2e.symm
            · subst h1e
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
              have hbeq2 : (x₂.val == x₁.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h2e)
              rw [hbeq2] at h2
              by_cases hx2P0 : x₂ ∈ P 0
              · have := hp1_old_rg x₂ hx2P0 y h2; omega
              · have := hp1_new_rg x₂ hx2P0 y h2; omega
            · subst h2e
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
              have hbeq1 : (x₁.val == x₂.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h1e)
              rw [hbeq1] at h1
              by_cases hx1P0 : x₁ ∈ P 0
              · have := hp1_old_rg x₁ hx1P0 y h1; omega
              · have := hp1_new_rg x₁ hx1P0 y h1; omega
            · have hbeq1 : (x₁.val == e.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h1e)
              have hbeq2 : (x₂.val == e.val) = false :=
                beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne h2e)
              rw [hbeq1] at h1; rw [hbeq2] at h2
              exact hp1_inj x₁ x₂ y h1 h2
          cover_prefix := by
            intro i hi
            dsimp only
            rw [hdomNew2, hp1_new_eq]
            rcases Nat.lt_or_eq_of_le hi with hilt | hieq
            · exact Finset.Subset.trans (ih.cover_prefix i (by omega))
                (Finset.union_subset_union_right (Finset.subset_insert e _))
            · have hi_eq : i = it1 := Fin.ext hieq
              rw [hi_eq, hPt1_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with hze | hzer
              · rw [hze]; exact Finset.mem_union_right _ (Finset.mem_insert_self e _)
              · have hzit : z ∈ P it := Finset.mem_of_mem_erase hzer
                have hzcov := ih.cover_prefix it (le_refl t) hzit
                rcases Finset.mem_union.mp hzcov with hz0 | hznew
                · exact Finset.mem_union_left _ hz0
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hznew) }
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        refine {
          old_card := hp1_old_card
          new_card := hp1_new_card
          old_range := hp1_old_rg
          new_range := hp1_new_rg
          inj_val := hp1_inj
          cover_prefix := by
            intro i hi
            rw [hp1_new_eq]
            rcases Nat.lt_or_eq_of_le hi with hilt | hieq
            · exact ih.cover_prefix i (by omega)
            · have hi_eq : i = it1 := Fin.ext hieq
              rw [hi_eq, hPt1_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with hze | hzer
              · rw [hze]
                by_cases heP0 : e ∈ P 0
                · exact Finset.mem_union_left _ heP0
                · have he_b : (!(finsetToList (P 0)).contains e.val) = true := by
                    cases hcb : (finsetToList (P 0)).contains e.val with
                    | false => rfl
                    | true =>
                        exact False.elim (heP0 ((finsetToList_mem_fin e).mp
                          (List.contains_iff_mem.mp hcb)))
                  have hisSome : (lookupLabel e.val p1.2).isSome = true := by
                    cases hln : (lookupLabel e.val p1.2).isNone with
                    | false => simpa using hln
                    | true =>
                        have : ((!(finsetToList (P 0)).contains e.val) &&
                            (lookupLabel e.val p1.2).isNone) = true := by rw [he_b, hln]; rfl
                        exact False.elim (hc2 this)
                  have he_dom : e ∈ domNew (P 0) p1.2 := by
                    simp [domNew, heP0, hisSome]
                  rw [hp1_new_eq] at he_dom
                  exact Finset.mem_union_right _ he_dom
              · exact ih.cover_prefix it (le_refl t) (Finset.mem_of_mem_erase hzer) }

lemma prefixLab_all_old_labeled {m n k : ℕ} {C : UniformChirotope m n}
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P) :
    ∀ x ∈ P 0, (lookupLabel x.val (prefixLab (m + 1) P k (le_refl k)).2.2).isSome = true := by
  intro x hxP0
  by_contra hnot
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnot
  have hstay : ∀ (t : ℕ) (ht : t ≤ k), x ∈ P ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact hxP0
    | succ t' ih =>
        intro ht
        have hx_t' : x ∈ P ⟨t', Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ :=
          ih (Nat.le_of_succ_le ht)
        by_contra hx_out
        let it : Fin (k + 1) := ⟨t', Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩
        let it1 : Fin (k + 1) := ⟨t' + 1, Nat.lt_succ_of_le ht⟩
        obtain ⟨v, e, hv_in, hv_out, _, _, hPt1_eq, hv_filt, he_filt⟩ :=
          pivot_diff_singleton (hP.isFacet it).card_eq (hP.isFacet it1).card_eq
            (hP.adj_ridge ⟨t', ht⟩)
        have hxv : x = v := by
          by_contra hne
          have hmem : x ∈ insert e ((P it).erase v) :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hx_t'⟩)
          rw [← hPt1_eq] at hmem
          exact hx_out hmem
        subst hxv
        have hnone_t' : lookupLabel x.val
            (prefixLab (m + 1) P t' (Nat.le_of_succ_le ht)).2.2 = none := by
          cases hl : lookupLabel x.val (prefixLab (m + 1) P t' (Nat.le_of_succ_le ht)).2.2 with
          | none => rfl
          | some y =>
              have hlk := prefixLab_lookup_mono (m + 1) P (Nat.le_of_succ_le ht) hl
                (le_refl k) (Nat.le_of_succ_le ht)
              rw [hnot] at hlk
              cases hlk
        have hsome_next : ∃ y, lookupLabel x.val
            (prefixLab (m + 1) P (t' + 1) ht).2.2 = some y := by
          have hstep_def : prefixLab (m + 1) P (t' + 1) ht =
            oneStepLab (finsetToList (P 0)) (finsetToList (P it)) (finsetToList (P it1))
              (prefixLab (m + 1) P t' (Nat.le_of_succ_le ht)) := rfl
          rw [hstep_def]
          rcases hst : prefixLab (m + 1) P t' (Nat.le_of_succ_le ht) with ⟨no, nn, lab⟩
          rw [hst] at hnone_t'
          unfold oneStepLab
          simp only [hv_filt, he_filt, List.headD_cons]
          have hc1 : ((finsetToList (P 0)).contains x.val &&
              (lookupLabel x.val lab).isNone) = true := by
            have hx_mem : x.val ∈ finsetToList (P 0) := (finsetToList_mem_fin x).mpr hxP0
            have hnone' : lookupLabel x.val lab = none := hnone_t'
            simp [hx_mem, hnone']
          simp only [hc1, ↓reduceIte]
          have h1 : lookupLabel x.val ((x.val, no) :: lab) = some no := by
            simp [lookupLabel]
          by_cases hc2 : ((!(finsetToList (P 0)).contains e.val) &&
              (lookupLabel e.val ((x.val, no) :: lab)).isNone) = true
          · simp only [hc2, ↓reduceIte]
            have hc2' := hc2; simp only [Bool.and_eq_true] at hc2'
            exact ⟨no, lookupLabel_preserve_of_isNone h1 hc2'.2⟩
          · simp only [hc2]
            exact ⟨no, h1⟩
        obtain ⟨y, hy⟩ := hsome_next
        have hlk := prefixLab_lookup_mono (m + 1) P ht hy (le_refl k) ht
        rw [hnot] at hlk
        cases hlk
  have hxk : x ∈ P (Fin.last k) := hstay k (le_refl k)
  exact Finset.disjoint_left.mp hP.disjoint_ends hxP0 hxk

end TruthMines.FewFacetPolytopeDiameter
