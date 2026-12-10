import TruthMines.FewFacetPolytopeDiameter.ChirotopeEncodingSoundness

/-!
# Soundness of All 14 `encode_path.py` Chirotope and Pseudomanifold Ridge Clause Schemas

This module defines the typed rule witnesses (`ClauseRule`) corresponding 1-to-1 to every clause
emitted by `experiments/diameter-six-polytopes-thirteen-facets/encode_path.py` (including all three
`ridges=True` families) and proves that every generated clause evaluates to `true` on
`canonicalAssign C (P 0)` whenever `C : UniformChirotope m n` (`m + 2 ≤ n`, `1 ≤ k`) realizes an
end-disjoint facet geodesic `P` with `P 0` positively oriented.

Combined with `checkRUP_sound`, `verifyPathRefutation_sound` certifies that a pure-kernel RUP
refutation (`verifyPathRefutation m n k path rules steps = true`) rules out every uniform chirotope
realizing `path`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-! ## Section 1: Sorted bounded vertex lists and `Finset (Fin n)` correspondence -/

/-- Insert `x` into a strictly sorted `List ℕ` without duplicates. -/
def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedNat x ys

/-- Boolean check that a `List ℕ` is strictly increasing. -/
def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && isStrictSorted (y :: rest)

/-- Boolean check that `L` has length `len`, is strictly increasing, and has all entries `< n`. -/
def isSortedBounded (len n : ℕ) (L : List ℕ) : Bool :=
  (L.length == len) && isStrictSorted L && L.all (· < n)

lemma mem_insertSortedNat (x a : ℕ) :
    ∀ (L : List ℕ), a ∈ insertSortedNat x L ↔ a = x ∨ a ∈ L
  | [] => by simp [insertSortedNat]
  | y :: ys => by
      simp only [insertSortedNat]
      by_cases hlt : x < y
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (x == y) = true
        · have hxy : x = y := beq_iff_eq.mp heq
          subst hxy
          simp
        · have hne : ¬ (x == y) = true := heq
          simp only [Bool.not_eq_true] at hne
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_insertSortedNat x a ys]
          tauto

lemma listToFinset_insertSortedNat {n x : ℕ} (hx : x < n) (L : List ℕ) :
    listToFinset n (insertSortedNat x L) = insert ⟨x, hx⟩ (listToFinset n L) := by
  ext y
  simp only [listToFinset, Finset.mem_filter, Finset.mem_univ, true_and, mem_insertSortedNat,
    Finset.mem_insert, Fin.ext_iff]

lemma isStrictSorted_iff_pairwise :
    ∀ (L : List ℕ), isStrictSorted L = true ↔ L.Pairwise (· < ·)
  | [] => by simp [isStrictSorted]
  | [_] => by simp [isStrictSorted]
  | x :: y :: rest => by
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq,
        isStrictSorted_iff_pairwise (y :: rest)]
      constructor
      · rintro ⟨hxy, hp⟩
        refine List.Pairwise.cons (fun z hz => ?_) hp
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact hxy
        · exact lt_trans hxy ((List.pairwise_cons.mp hp).1 z hzr)
      · intro hxyr
        obtain ⟨hall, hp⟩ := List.pairwise_cons.mp hxyr
        exact ⟨hall y (List.mem_cons_self ..), hp⟩

lemma isSortedBounded_props {len n : ℕ} {L : List ℕ} (h : isSortedBounded len n L = true) :
    L.length = len ∧ L.Pairwise (· < ·) ∧ ∀ x ∈ L, x < n := by
  unfold isSortedBounded at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, (isStrictSorted_iff_pairwise L).mp h.1.2, h.2⟩

lemma listToFinset_erase_of_nodup {n a : ℕ} (ha : a < n) {L : List ℕ} (hnodup : L.Nodup) :
    listToFinset n (L.erase a) = (listToFinset n L).erase ⟨a, ha⟩ := by
  ext y
  simp only [listToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    hnodup.mem_erase_iff, Finset.mem_erase, ne_eq, Fin.ext_iff]

lemma card_and_orderEmb_of_isSortedBounded {len n : ℕ} {L : List ℕ}
    (h : isSortedBounded len n L = true) :
    ∃ hcard : (listToFinset n L).card = len,
      List.ofFn (fun i : Fin len => ((listToFinset n L).orderEmbOfFin hcard i).val) = L := by
  obtain ⟨hlen, hpair, hlt⟩ := isSortedBounded_props h
  let f : Fin len → Fin n := fun i =>
    ⟨L.get (i.cast hlen.symm), hlt _ (List.get_mem L (i.cast hlen.symm))⟩
  have hf_strict : StrictMono f := by
    intro i j hij
    exact List.pairwise_iff_get.mp hpair (i.cast hlen.symm) (j.cast hlen.symm) hij
  have hf_img : Finset.univ.image f = listToFinset n L := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, listToFinset, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.get_mem L (i.cast hlen.symm)
    · intro hy
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hy
      refine ⟨idx.cast hlen, ?_⟩
      ext
      simpa [f] using hidx
  have hcard : (listToFinset n L).card = len := by
    rw [← hf_img, Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]
  have hf_mem : ∀ i, f i ∈ listToFinset n L := fun i => by
    rw [← hf_img]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hf_eq : f = fun i => (listToFinset n L).orderEmbOfFin hcard i :=
    Finset.orderEmbOfFin_unique hcard hf_mem hf_strict
  refine ⟨hcard, ?_⟩
  have hf_val : ∀ i : Fin len,
      (((listToFinset n L).orderEmbOfFin hcard) i).val = (f i).val :=
    fun i => congr_arg Fin.val (congr_fun hf_eq.symm i)
  simp only [hf_val]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp [f]

private lemma ofFn_snoc_val {r n : ℕ} (τ : Fin r → Fin n) (x : Fin n) :
    List.ofFn (fun k : Fin (r + 1) => Fin.val (Fin.snoc (α := fun _ => Fin n) τ x k)) =
      List.ofFn (fun i : Fin r => (τ i).val) ++ [x.val] := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk_bound : k < r + 1 := by simpa using hk1
    rw [List.getElem_ofFn]
    by_cases hlt : k < r
    · have hk_eq : (⟨k, hk_bound⟩ : Fin (r + 1)) = (⟨k, hlt⟩ : Fin r).castSucc := rfl
      rw [hk_eq, Fin.snoc_castSucc, List.getElem_append_left (by simpa using hlt),
        List.getElem_ofFn]
    · have hk_r : k = r := by omega
      subst k
      have hk_last : (⟨r, hk_bound⟩ : Fin (r + 1)) = Fin.last r := rfl
      rw [hk_last, Fin.snoc_last, List.getElem_append_right (by simp)]
      simp

private lemma ofFn_append2_val {m n : ℕ} (S : Fin m → Fin n) (u v : Fin n) :
    List.ofFn (fun k : Fin (m + 2) => (append2 S u v k).val) =
      List.ofFn (fun i : Fin m => (S i).val) ++ [u.val, v.val] := by
  change List.ofFn (fun k : Fin (m + 2) =>
      Fin.val (Fin.snoc (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) S u) v k)) = _
  rw [ofFn_snoc_val, ofFn_snoc_val, List.append_assoc]
  rfl

/-! ## Section 2: `outsideList`, `sideLits`, and positive first-facet orientation -/

/-- Vertices `0 .. n-1` outside `T`, in increasing order. -/
def outsideList (n : ℕ) (T : List ℕ) : List ℕ :=
  (List.range n).filter (fun x => !T.contains x)

/-- Orientation literals `[chiLit (T ++ [x]) | x ∈ outsideList n T]` matching `side_lits(T)` in
`encode_path.py`. -/
def sideLits (n : ℕ) (T : List ℕ) : List Lit :=
  (outsideList n T).map (fun x => chiLit (T ++ [x]))

lemma mem_outsideList_iff {n : ℕ} {T : List ℕ} {x : ℕ} :
    x ∈ outsideList n T ↔ x < n ∧ x ∉ T := by
  simp [outsideList]

/-- `C` positively orients `F₀` when every vertex outside `F₀` has sign `+1` relative to the
sorted tuple of `F₀`. -/
def UniformChirotope.IsPosOrientedOn {m n : ℕ} (C : UniformChirotope m n)
    (F₀ : Finset (Fin n)) : Prop :=
  ∃ hcard : F₀.card = m + 1,
    ∀ x ∉ F₀, C.sign (Fin.snoc (fun i => F₀.orderEmbOfFin hcard i) x) = 1

lemma UniformChirotope.exists_posOriented_of_geodesic {m n k : ℕ}
    (C : UniformChirotope m n) {P : Fin (k + 1) → Finset (Fin n)}
    (hP : C.IsDisjointFacetGeodesic P) :
    ∃ C' : UniformChirotope m n, C'.IsDisjointFacetGeodesic P ∧ C'.IsPosOrientedOn (P 0) := by
  obtain ⟨hcard, s, hs, hall⟩ := hP.isFacet 0
  rcases hs with rfl | rfl
  · exact ⟨C, hP, hcard, hall⟩
  · refine ⟨C.neg, hP.neg, hcard, fun x hx => ?_⟩
    change -C.sign _ = 1
    rw [hall x hx]
    norm_num

open Classical in
private lemma eval_sideLit_of_isSortedBounded {m n : ℕ} (C : UniformChirotope m n)
    (P₀ : Finset (Fin n)) {T : List ℕ}
    (hcard : (listToFinset n T).card = m + 1)
    (hEqL : List.ofFn (fun i => ((listToFinset n T).orderEmbOfFin hcard i).val) = T)
    {x : ℕ} (hx : x ∈ outsideList n T) :
    (chiLit (T ++ [x])).eval (canonicalAssign C P₀) =
      decide (C.sign (Fin.snoc (fun i => (listToFinset n T).orderEmbOfFin hcard i)
        ⟨x, (mem_outsideList_iff.mp hx).1⟩) = 1) := by
  obtain ⟨hx_lt, hx_not⟩ := mem_outsideList_iff.mp hx
  let xFin : Fin n := ⟨x, hx_lt⟩
  have hx_not_fs : xFin ∉ listToFinset n T := by
    simp [listToFinset, xFin, hx_not]
  let eT : Fin (m + 1) → Fin n := fun i => (listToFinset n T).orderEmbOfFin hcard i
  have heT_inj : Function.Injective eT := ((listToFinset n T).orderEmbOfFin hcard).injective
  have heT_mem : ∀ i, eT i ∈ listToFinset n T :=
    fun i => (listToFinset n T).orderEmbOfFin_mem hcard i
  have hsnoc_inj : Function.Injective (Fin.snoc (α := fun _ => Fin n) eT xFin) :=
    UniformChirotope.snoc_injective_of_not_mem heT_inj (fun i h => hx_not_fs (h ▸ heT_mem i))
  have hlist : List.ofFn (fun k : Fin (m + 2) =>
      Fin.val (Fin.snoc (α := fun _ => Fin n) eT xFin k)) = T ++ [x] := by
    rw [ofFn_snoc_val, hEqL]
  rw [← hlist]
  exact eval_chiLit_eq_decide C P₀ hsnoc_inj

/-! ## Section 3: The 14 `encode_path.py` clause rules and semantic soundness -/

/-- Helper emitting two literals for one `(u, v, s)` pair in a 3-term Grassmann–Plücker clause. -/
def gpPairLits (u v : Lit) (sPos tPos bit : Bool) : List Lit :=
  let uPos := bit
  let vPos := (uPos == (tPos == sPos))
  [if uPos then u.neg else u, if vPos then v.neg else v]

/-- Typed rule witness for every clause schema in `encode_path.py` (with `ridges=True`). -/
inductive ClauseRule where
  | gp               (sigma : List ℕ) (a b c e : ℕ) (tPos b1 b2 b3 : Bool)
  | facIfAllPos      (T : List ℕ)
  | facIfAllNeg      (T : List ℕ)
  | pathSideEq1      (step i : ℕ)
  | pathSideEq2      (step i : ℕ)
  | orientFirst
  | reachStart
  | reachStay        (j : ℕ) (T : List ℕ)
  | reachStep        (j : ℕ) (T : List ℕ) (a b : ℕ)
  | notReachEnd
  | ridgeSideEq1     (T : List ℕ) (i : ℕ)
  | ridgeSideEq2     (T : List ℕ) (i : ℕ)
  | ridgeSecondFacet (P : List ℕ) (a : ℕ)
  | ridgeNoThree     (R : List ℕ) (w1 w2 w3 : ℕ)
  deriving DecidableEq, Repr

/-- Validate side conditions and materialize a `ClauseRule` into a concrete `Clause`. -/
def ClauseRule.toClause? (m n k : ℕ) (path : List (List ℕ)) : ClauseRule → Option Clause
  | .gp sigma a b c e tPos b1 b2 b3 =>
      if isSortedBounded m n sigma && decide (a < b ∧ b < c ∧ c < e ∧ e < n) &&
          !sigma.contains a && !sigma.contains b && !sigma.contains c && !sigma.contains e then
        some (gpPairLits (chiLit (sigma ++ [a, b])) (chiLit (sigma ++ [c, e])) true tPos b1 ++
              gpPairLits (chiLit (sigma ++ [a, c])) (chiLit (sigma ++ [b, e])) false tPos b2 ++
              gpPairLits (chiLit (sigma ++ [a, e])) (chiLit (sigma ++ [b, c])) true tPos b3)
      else none
  | .facIfAllPos T =>
      if isSortedBounded (m + 1) n T then
        some ((sideLits n T).map Lit.neg ++ [⟨facVar T, true⟩])
      else none
  | .facIfAllNeg T =>
      if isSortedBounded (m + 1) n T then
        some (sideLits n T ++ [⟨facVar T, true⟩])
      else none
  | .pathSideEq1 step i =>
      match path[step]? with
      | none => none
      | some F =>
          if isSortedBounded (m + 1) n F then
            let ls := sideLits n F
            match ls[i]?, ls[i + 1]? with
            | some l1, some l2 => some [l1, l2.neg]
            | _, _ => none
          else none
  | .pathSideEq2 step i =>
      match path[step]? with
      | none => none
      | some F =>
          if isSortedBounded (m + 1) n F then
            let ls := sideLits n F
            match ls[i]?, ls[i + 1]? with
            | some l1, some l2 => some [l1.neg, l2]
            | _, _ => none
          else none
  | .orientFirst =>
      match path[0]? with
      | none => none
      | some F0 =>
          if isSortedBounded (m + 1) n F0 then
            match (sideLits n F0)[0]? with
            | some l0 => some [l0]
            | none => none
          else none
  | .reachStart =>
      match path[0]? with
      | none => none
      | some F0 =>
          if isSortedBounded (m + 1) n F0 then
            some [⟨reachVar n 0 F0, true⟩]
          else none
  | .reachStay j T =>
      if decide (j + 1 < k) && isSortedBounded (m + 1) n T then
        some [⟨reachVar n j T, false⟩, ⟨reachVar n (j + 1) T, true⟩]
      else none
  | .reachStep j T a b =>
      if decide (j + 1 < k) && isSortedBounded (m + 1) n T &&
          T.contains a && decide (b < n) && !T.contains b then
        let T2 := insertSortedNat b (T.erase a)
        some [⟨reachVar n j T, false⟩, ⟨facVar T2, false⟩, ⟨reachVar n (j + 1) T2, true⟩]
      else none
  | .notReachEnd =>
      if decide (1 ≤ k) then
        match path[k]? with
        | none => none
        | some Fk =>
            if isSortedBounded (m + 1) n Fk then
              some [⟨reachVar n (k - 1) Fk, false⟩]
            else none
      else none
  | .ridgeSideEq1 T i =>
      if isSortedBounded (m + 1) n T then
        let ls := sideLits n T
        match ls[i]?, ls[i + 1]? with
        | some l1, some l2 => some [⟨facVar T, false⟩, l1, l2.neg]
        | _, _ => none
      else none
  | .ridgeSideEq2 T i =>
      if isSortedBounded (m + 1) n T then
        let ls := sideLits n T
        match ls[i]?, ls[i + 1]? with
        | some l1, some l2 => some [⟨facVar T, false⟩, l1.neg, l2]
        | _, _ => none
      else none
  | .ridgeSecondFacet P a =>
      if isSortedBounded (m + 1) n P && P.contains a then
        let R := P.erase a
        some (⟨facVar P, false⟩ ::
          (outsideList n P).map (fun w => ⟨facVar (insertSortedNat w R), true⟩))
      else none
  | .ridgeNoThree R w1 w2 w3 =>
      if isSortedBounded m n R && decide (w1 < w2 ∧ w2 < w3 ∧ w3 < n) &&
          !R.contains w1 && !R.contains w2 && !R.contains w3 then
        some [⟨facVar (insertSortedNat w1 R), false⟩,
              ⟨facVar (insertSortedNat w2 R), false⟩,
              ⟨facVar (insertSortedNat w3 R), false⟩]
      else none

private lemma gpPairLits_false_signs {σ : ℕ → Bool} {u v : Lit} {su sv : Int}
    (hsu_vals : su = 1 ∨ su = -1) (hsv_vals : sv = 1 ∨ sv = -1)
    (hu : u.eval σ = decide (su = 1)) (hv : v.eval σ = decide (sv = 1))
    {sPos tPos bit : Bool}
    (hfalse : (gpPairLits u v sPos tPos bit).any (Lit.eval σ) = false) :
    su * sv = (if tPos then 1 else -1) * (if sPos then 1 else -1) := by
  unfold gpPairLits at hfalse
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hfalse
  rcases hfalse with ⟨h1, h2⟩
  rcases hsu_vals with rfl | rfl <;> rcases hsv_vals with rfl | rfl <;>
    cases sPos <;> cases tPos <;> cases bit <;>
    simp_all [Lit.eval_neg]

open Classical in
private lemma sideLits_adj_eval_eq {m n : ℕ} (C : UniformChirotope m n) (P₀ : Finset (Fin n))
    {T : List ℕ} (hT : isSortedBounded (m + 1) n T = true)
    (hFac : C.IsFacet (listToFinset n T)) {i : ℕ} {l1 l2 : Lit}
    (hl1 : (sideLits n T)[i]? = some l1) (hl2 : (sideLits n T)[i + 1]? = some l2) :
    l1.eval (canonicalAssign C P₀) = l2.eval (canonicalAssign C P₀) := by
  obtain ⟨hcard, hEqL⟩ := card_and_orderEmb_of_isSortedBounded hT
  obtain ⟨hcard', s, _, hall⟩ := hFac
  unfold sideLits at hl1 hl2
  rw [List.getElem?_map] at hl1 hl2
  cases hx1 : (outsideList n T)[i]? with
  | none => simp [hx1] at hl1
  | some x1 =>
      cases hx2 : (outsideList n T)[i + 1]? with
      | none => simp [hx2] at hl2
      | some x2 =>
          rw [hx1] at hl1; rw [hx2] at hl2
          simp only [Option.map_some, Option.some.injEq] at hl1 hl2
          subst hl1; subst hl2
          have hmem1 : x1 ∈ outsideList n T := List.mem_of_getElem? hx1
          have hmem2 : x2 ∈ outsideList n T := List.mem_of_getElem? hx2
          rw [eval_sideLit_of_isSortedBounded C P₀ hcard hEqL hmem1,
            eval_sideLit_of_isSortedBounded C P₀ hcard hEqL hmem2]
          have hnot1 : (⟨x1, (mem_outsideList_iff.mp hmem1).1⟩ : Fin n) ∉ listToFinset n T := by
            simp [listToFinset, (mem_outsideList_iff.mp hmem1).2]
          have hnot2 : (⟨x2, (mem_outsideList_iff.mp hmem2).1⟩ : Fin n) ∉ listToFinset n T := by
            simp [listToFinset, (mem_outsideList_iff.mp hmem2).2]
          have hs1 : C.sign (Fin.snoc (fun j => (listToFinset n T).orderEmbOfFin hcard j)
              ⟨x1, (mem_outsideList_iff.mp hmem1).1⟩) = s := hall _ hnot1
          have hs2 : C.sign (Fin.snoc (fun j => (listToFinset n T).orderEmbOfFin hcard j)
              ⟨x2, (mem_outsideList_iff.mp hmem2).1⟩) = s := hall _ hnot2
          rw [hs1, hs2]

open Classical in
/-- **Complete soundness of `ClauseRule.toClause?`**: if `C` (`m + 2 ≤ n`) realizes an end-disjoint
facet geodesic `P : Fin (k + 1) → Finset (Fin n)` with `P 0` positively oriented and `path`
representing `P`, then every clause produced by `ClauseRule.toClause?` evaluates to `true` under
`canonicalAssign C (P 0)`. -/
theorem ClauseRule.toClause?_sound {m n k : ℕ} (C : UniformChirotope m n) (hm : m + 2 ≤ n)
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P)
    (hpos : C.IsPosOrientedOn (P 0))
    {path : List (List ℕ)} (hpath_len : path.length = k + 1)
    (hpath_eq : ∀ s : Fin (k + 1), listToFinset n (path[s.val]'(by omega)) = P s)
    {r : ClauseRule} {cl : Clause} (hcl : r.toClause? m n k path = some cl) :
    evalClause (canonicalAssign C (P 0)) cl = true := by
  let σ := canonicalAssign C (P 0)
  change evalClause σ cl = true
  cases r with
  | gp sigma a b c e tPos b1 b2 b3 =>
      simp only [ClauseRule.toClause?, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl
      split_ifs at hcl with hcond
      obtain rfl := Option.some.inj hcl
      rcases hcond with ⟨⟨⟨⟨⟨hS_sb, hab, hbc, hce, hen⟩, ha_not⟩, hb_not⟩, hc_not⟩, he_not⟩
      obtain ⟨hcard, hEqL⟩ := card_and_orderEmb_of_isSortedBounded hS_sb
      let Rfs := listToFinset n sigma
      let S : Fin m → Fin n := fun i => Rfs.orderEmbOfFin hcard i
      have ha_lt : a < n := by omega
      have hb_lt : b < n := by omega
      have hc_lt : c < n := by omega
      let a' : Fin n := ⟨a, ha_lt⟩
      let b' : Fin n := ⟨b, hb_lt⟩
      let c' : Fin n := ⟨c, hc_lt⟩
      let e' : Fin n := ⟨e, hen⟩
      have ha_mem : a' ∉ Rfs := by simp [Rfs, listToFinset] at ha_not ⊢; exact ha_not
      have hb_mem : b' ∉ Rfs := by simp [Rfs, listToFinset] at hb_not ⊢; exact hb_not
      have hc_mem : c' ∉ Rfs := by simp [Rfs, listToFinset] at hc_not ⊢; exact hc_not
      have he_mem : e' ∉ Rfs := by simp [Rfs, listToFinset] at he_not ⊢; exact he_not
      have hab_ne : a' ≠ b' := fun h => by have := congr_arg Fin.val h; dsimp [a', b'] at this; omega
      have hac_ne : a' ≠ c' := fun h => by have := congr_arg Fin.val h; dsimp [a', c'] at this; omega
      have hae_ne : a' ≠ e' := fun h => by have := congr_arg Fin.val h; dsimp [a', e'] at this; omega
      have hbc_ne : b' ≠ c' := fun h => by have := congr_arg Fin.val h; dsimp [b', c'] at this; omega
      have hbe_ne : b' ≠ e' := fun h => by have := congr_arg Fin.val h; dsimp [b', e'] at this; omega
      have hce_ne : c' ≠ e' := fun h => by have := congr_arg Fin.val h; dsimp [c', e'] at this; omega
      have hinj_ab := UniformChirotope.append2_injective_of_not_mem hcard ha_mem hb_mem hab_ne
      have hinj_ce := UniformChirotope.append2_injective_of_not_mem hcard hc_mem he_mem hce_ne
      have hinj_ac := UniformChirotope.append2_injective_of_not_mem hcard ha_mem hc_mem hac_ne
      have hinj_be := UniformChirotope.append2_injective_of_not_mem hcard hb_mem he_mem hbe_ne
      have hinj_ae := UniformChirotope.append2_injective_of_not_mem hcard ha_mem he_mem hae_ne
      have hinj_bc := UniformChirotope.append2_injective_of_not_mem hcard hb_mem hc_mem hbc_ne
      have heval_pair : ∀ (u' v' : Fin n),
          Function.Injective (append2 S u' v') →
          (chiLit (sigma ++ [u'.val, v'.val])).eval σ = decide (C.sign (append2 S u' v') = 1) := by
        intro u' v' hinj
        have hlist : List.ofFn (fun k : Fin (m + 2) => (append2 S u' v' k).val) =
            sigma ++ [u'.val, v'.val] := by
          rw [ofFn_append2_val, hEqL]
        rw [← hlist]
        exact eval_chiLit_eq_decide C (P 0) hinj
      by_contra hnot_true
      simp only [Bool.not_eq_true] at hnot_true
      unfold evalClause at hnot_true
      simp only [List.any_append, Bool.or_eq_false_iff] at hnot_true
      rcases hnot_true with ⟨⟨hf1, hf2⟩, hf3⟩
      have hp1 := gpPairLits_false_signs (C.sign_values hinj_ab) (C.sign_values hinj_ce)
        (heval_pair a' b' hinj_ab) (heval_pair c' e' hinj_ce) hf1
      have hp2 := gpPairLits_false_signs (C.sign_values hinj_ac) (C.sign_values hinj_be)
        (heval_pair a' c' hinj_ac) (heval_pair b' e' hinj_be) hf2
      have hp3 := gpPairLits_false_signs (C.sign_values hinj_ae) (C.sign_values hinj_bc)
        (heval_pair a' e' hinj_ae) (heval_pair b' c' hinj_bc) hf3
      apply C.plucker S a' b' c' e' hinj_ab hinj_ce hinj_ac hinj_be hinj_ae hinj_bc
      cases tPos <;> simp at hp1 hp2 hp3 <;> exact ⟨by linarith, by linarith⟩
  | facIfAllPos T =>
      simp only [ClauseRule.toClause?] at hcl
      split_ifs at hcl with hT
      obtain rfl := Option.some.inj hcl
      obtain ⟨hcard, hEqL⟩ := card_and_orderEmb_of_isSortedBounded hT
      by_contra hnot_true
      simp only [Bool.not_eq_true, evalClause, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_false_iff, List.any_eq_false] at hnot_true
      rcases hnot_true with ⟨hall_neg, hfac_false⟩
      have hnot_fac : ¬ C.IsFacet (listToFinset n T) := by
        unfold Lit.eval at hfac_false
        rw [show σ (facVar T) = decide (C.IsFacet (listToFinset n T)) from
          canonicalAssign_facVar C (P 0) T] at hfac_false
        simpa using hfac_false
      apply hnot_fac
      refine ⟨hcard, 1, Or.inl rfl, fun y hy => ?_⟩
      have hy_out : y.val ∈ outsideList n T := by
        rw [mem_outsideList_iff]
        refine ⟨y.isLt, fun hmem => hy ?_⟩
        simp [listToFinset, hmem]
      have hl_mem : (chiLit (T ++ [y.val])).neg ∈ (sideLits n T).map Lit.neg :=
        List.mem_map_of_mem (List.mem_map_of_mem hy_out)
      have hl_neg_false : (chiLit (T ++ [y.val])).neg.eval σ = false := by
        simpa using hall_neg _ hl_mem
      have hl_true : (chiLit (T ++ [y.val])).eval σ = true := by
        rw [Lit.eval_neg] at hl_neg_false
        simpa using hl_neg_false
      rw [eval_sideLit_of_isSortedBounded C (P 0) hcard hEqL hy_out] at hl_true
      exact of_decide_eq_true hl_true
  | facIfAllNeg T =>
      simp only [ClauseRule.toClause?] at hcl
      split_ifs at hcl with hT
      obtain rfl := Option.some.inj hcl
      obtain ⟨hcard, hEqL⟩ := card_and_orderEmb_of_isSortedBounded hT
      by_contra hnot_true
      simp only [Bool.not_eq_true, evalClause, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_false_iff, List.any_eq_false] at hnot_true
      rcases hnot_true with ⟨hall_pos, hfac_false⟩
      have hnot_fac : ¬ C.IsFacet (listToFinset n T) := by
        unfold Lit.eval at hfac_false
        rw [show σ (facVar T) = decide (C.IsFacet (listToFinset n T)) from
          canonicalAssign_facVar C (P 0) T] at hfac_false
        simpa using hfac_false
      apply hnot_fac
      refine ⟨hcard, -1, Or.inr rfl, fun y hy => ?_⟩
      have hy_out : y.val ∈ outsideList n T := by
        rw [mem_outsideList_iff]
        refine ⟨y.isLt, fun hmem => hy ?_⟩
        simp [listToFinset, hmem]
      have hl_mem : chiLit (T ++ [y.val]) ∈ sideLits n T := List.mem_map_of_mem hy_out
      have hl_false : (chiLit (T ++ [y.val])).eval σ = false := by
        simpa using hall_pos _ hl_mem
      rw [eval_sideLit_of_isSortedBounded C (P 0) hcard hEqL hy_out] at hl_false
      have hne1 : C.sign (Fin.snoc (fun i => (listToFinset n T).orderEmbOfFin hcard i) y) ≠ 1 :=
        of_decide_eq_false hl_false
      have hsnoc_inj : Function.Injective
          (Fin.snoc (fun i => (listToFinset n T).orderEmbOfFin hcard i) y) :=
        UniformChirotope.snoc_injective_of_not_mem
          ((listToFinset n T).orderEmbOfFin hcard).injective
          (fun i h => hy (h ▸ (listToFinset n T).orderEmbOfFin_mem hcard i))
      rcases C.sign_values hsnoc_inj with h1 | hm1
      · exact (hne1 h1).elim
      · exact hm1
  | pathSideEq1 step i =>
      simp only [ClauseRule.toClause?] at hcl
      cases hF : path[step]? with
      | none => simp [hF] at hcl
      | some F =>
          rw [hF] at hcl; dsimp only at hcl
          split_ifs at hcl with hFsb
          cases hl1 : (sideLits n F)[i]? with
          | none => simp [hl1] at hcl
          | some l1 =>
              cases hl2 : (sideLits n F)[i + 1]? with
              | none => simp [hl1, hl2] at hcl
              | some l2 =>
                  rw [hl1, hl2] at hcl
                  obtain rfl := Option.some.inj hcl
                  have hstep_lt : step < path.length := (List.getElem?_eq_some_iff.mp hF).1
                  have hF_eq : path[step]'hstep_lt = F := (List.getElem?_eq_some_iff.mp hF).2
                  have hFacF : C.IsFacet (listToFinset n F) := by
                    rw [← hF_eq, hpath_eq ⟨step, by omega⟩]
                    exact hP.isFacet _
                  have heq := sideLits_adj_eval_eq C (P 0) hFsb hFacF hl1 hl2
                  simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false]
                  rw [Lit.eval_neg, ← heq]
                  cases l1.eval σ <;> rfl
  | pathSideEq2 step i =>
      simp only [ClauseRule.toClause?] at hcl
      cases hF : path[step]? with
      | none => simp [hF] at hcl
      | some F =>
          rw [hF] at hcl; dsimp only at hcl
          split_ifs at hcl with hFsb
          cases hl1 : (sideLits n F)[i]? with
          | none => simp [hl1] at hcl
          | some l1 =>
              cases hl2 : (sideLits n F)[i + 1]? with
              | none => simp [hl1, hl2] at hcl
              | some l2 =>
                  rw [hl1, hl2] at hcl
                  obtain rfl := Option.some.inj hcl
                  have hstep_lt : step < path.length := (List.getElem?_eq_some_iff.mp hF).1
                  have hF_eq : path[step]'hstep_lt = F := (List.getElem?_eq_some_iff.mp hF).2
                  have hFacF : C.IsFacet (listToFinset n F) := by
                    rw [← hF_eq, hpath_eq ⟨step, by omega⟩]
                    exact hP.isFacet _
                  have heq := sideLits_adj_eval_eq C (P 0) hFsb hFacF hl1 hl2
                  simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false]
                  rw [Lit.eval_neg, ← heq]
                  cases l1.eval σ <;> rfl
  | orientFirst =>
      simp only [ClauseRule.toClause?] at hcl
      cases hF0 : path[0]? with
      | none => simp [hF0] at hcl
      | some F0 =>
          rw [hF0] at hcl; dsimp only at hcl
          split_ifs at hcl with hF0sb
          cases hl0 : (sideLits n F0)[0]? with
          | none => simp [hl0] at hcl
          | some l0 =>
              rw [hl0] at hcl
              obtain rfl := Option.some.inj hcl
              obtain ⟨hcard, hEqL⟩ := card_and_orderEmb_of_isSortedBounded hF0sb
              unfold sideLits at hl0
              rw [List.getElem?_map] at hl0
              cases hx0 : (outsideList n F0)[0]? with
              | none => simp [hx0] at hl0
              | some x0 =>
                  rw [hx0] at hl0
                  simp only [Option.map_some, Option.some.injEq] at hl0
                  subst hl0
                  have hmem0 : x0 ∈ outsideList n F0 := List.mem_of_getElem? hx0
                  have hF0_eq : path[0]'(by omega) = F0 := (List.getElem?_eq_some_iff.mp hF0).2
                  have hP0_eq : listToFinset n F0 = P 0 := by
                    rw [← hF0_eq]; exact hpath_eq 0
                  obtain ⟨hcardP0, hpos_all⟩ := hpos
                  simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false]
                  rw [eval_sideLit_of_isSortedBounded C (P 0) hcard hEqL hmem0]
                  have hnot0 : (⟨x0, (mem_outsideList_iff.mp hmem0).1⟩ : Fin n) ∉ P 0 := by
                    rw [← hP0_eq]
                    simp [listToFinset, (mem_outsideList_iff.mp hmem0).2]
                  have hEmb : (fun i => (listToFinset n F0).orderEmbOfFin hcard i) =
                      (fun i => (P 0).orderEmbOfFin hcardP0 i) := by
                    have hgen : ∀ (S1 S2 : Finset (Fin n)) (hEq : S1 = S2)
                        (hc1 : S1.card = m + 1) (hc2 : S2.card = m + 1),
                        (fun i => S1.orderEmbOfFin hc1 i) = (fun i => S2.orderEmbOfFin hc2 i) := by
                      rintro S1 _ rfl _ _; rfl
                    exact hgen _ _ hP0_eq hcard hcardP0
                  rw [hEmb, hpos_all _ hnot0]
                  rfl
  | reachStart =>
      simp only [ClauseRule.toClause?] at hcl
      cases hF0 : path[0]? with
      | none => simp [hF0] at hcl
      | some F0 =>
          rw [hF0] at hcl; dsimp only at hcl
          split_ifs at hcl with hF0sb
          obtain rfl := Option.some.inj hcl
          have hlt0 : ∀ a ∈ F0, a < n := (isSortedBounded_props hF0sb).2.2
          have hF0_eq : path[0]'(by omega) = F0 := (List.getElem?_eq_some_iff.mp hF0).2
          have hP0_eq : listToFinset n F0 = P 0 := by rw [← hF0_eq]; exact hpath_eq 0
          simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false]
          unfold Lit.eval
          rw [show σ (reachVar n 0 F0) =
            decide (C.ReachWithin (P 0) 0 (listToFinset n F0)) from
            canonicalAssign_reachVar C (P 0) 0 hlt0, hP0_eq]
          simp [UniformChirotope.ReachWithin]
  | reachStay j T =>
      simp only [ClauseRule.toClause?, Bool.and_eq_true, decide_eq_true_eq] at hcl
      split_ifs at hcl with hcond
      obtain rfl := Option.some.inj hcl
      have hltT : ∀ a ∈ T, a < n := (isSortedBounded_props hcond.2).2.2
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false]
      unfold Lit.eval
      rw [show σ (reachVar n j T) = decide (C.ReachWithin (P 0) j (listToFinset n T)) from
          canonicalAssign_reachVar C (P 0) j hltT,
        show σ (reachVar n (j + 1) T) = decide (C.ReachWithin (P 0) (j + 1) (listToFinset n T)) from
          canonicalAssign_reachVar C (P 0) (j + 1) hltT]
      by_cases hr : C.ReachWithin (P 0) j (listToFinset n T)
      · have hr' : C.ReachWithin (P 0) (j + 1) (listToFinset n T) := Or.inl hr
        simp [hr, hr']
      · simp [hr]
  | reachStep j T a b =>
      simp only [ClauseRule.toClause?, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl
      split_ifs at hcl with hcond
      obtain rfl := Option.some.inj hcl
      rcases hcond with ⟨⟨⟨⟨_, hTsb⟩, ha_in⟩, hb_lt⟩, hb_not⟩
      obtain ⟨_, hpairT, hltT⟩ := isSortedBounded_props hTsb
      obtain ⟨hcardT, _⟩ := card_and_orderEmb_of_isSortedBounded hTsb
      have ha_mem : a ∈ T := List.contains_iff_mem.mp ha_in
      have hb_nmem : b ∉ T := fun h => by
        rw [List.contains_iff_mem.mpr h] at hb_not; cases hb_not
      let T2 := insertSortedNat b (T.erase a)
      have hltT2 : ∀ x ∈ T2, x < n := by
        intro x hx
        rcases (mem_insertSortedNat b x (T.erase a)).mp hx with rfl | hxe
        · exact hb_lt
        · exact hltT x (List.mem_of_mem_erase hxe)
      have ha_lt : a < n := hltT a ha_mem
      have hT2_fs : listToFinset n T2 =
          insert ⟨b, hb_lt⟩ ((listToFinset n T).erase ⟨a, ha_lt⟩) := by
        dsimp [T2]
        rw [listToFinset_insertSortedNat hb_lt,
          listToFinset_erase_of_nodup ha_lt (hpairT.imp ne_of_lt)]
      change (Lit.eval σ ⟨reachVar n j T, false⟩ ||
        (Lit.eval σ ⟨facVar T2, false⟩ ||
          (Lit.eval σ ⟨reachVar n (j + 1) T2, true⟩ || false))) = true
      unfold Lit.eval
      rw [show σ (reachVar n j T) = decide (C.ReachWithin (P 0) j (listToFinset n T)) from
          canonicalAssign_reachVar C (P 0) j hltT,
        show σ (facVar T2) = decide (C.IsFacet (listToFinset n T2)) from
          canonicalAssign_facVar C (P 0) T2,
        show σ (reachVar n (j + 1) T2) =
          decide (C.ReachWithin (P 0) (j + 1) (listToFinset n T2)) from
          canonicalAssign_reachVar C (P 0) (j + 1) hltT2]
      by_cases hr : C.ReachWithin (P 0) j (listToFinset n T)
      · by_cases hf : C.IsFacet (listToFinset n T2)
        · have hinter_eq : listToFinset n T ∩ listToFinset n T2 =
              (listToFinset n T).erase ⟨a, ha_lt⟩ := by
            rw [hT2_fs]
            ext y
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hyT, rfl | ⟨hyne, _⟩⟩
              · simp [listToFinset, hb_nmem] at hyT
              · exact ⟨hyne, hyT⟩
            · rintro ⟨hyne, hyT⟩
              exact ⟨hyT, Or.inr ⟨hyne, hyT⟩⟩
          have ha_fs : (⟨a, ha_lt⟩ : Fin n) ∈ listToFinset n T := by
            simp [listToFinset, ha_mem]
          have hinter_card : (listToFinset n T ∩ listToFinset n T2).card = m := by
            rw [hinter_eq, Finset.card_erase_of_mem ha_fs, hcardT]
            omega
          have hr' : C.ReachWithin (P 0) (j + 1) (listToFinset n T2) :=
            Or.inr ⟨listToFinset n T, hr, hf, hinter_card⟩
          simp [hr, hf, hr']
        · simp [hr, hf]
      · simp [hr]
  | notReachEnd =>
      simp only [ClauseRule.toClause?, decide_eq_true_eq] at hcl
      split_ifs at hcl with hk1
      cases hFk : path[k]? with
      | none => simp [hFk] at hcl
      | some Fk =>
          rw [hFk] at hcl; dsimp only at hcl
          split_ifs at hcl with hFksb
          obtain rfl := Option.some.inj hcl
          have hltFk : ∀ a ∈ Fk, a < n := (isSortedBounded_props hFksb).2.2
          have hFk_eq : path[k]'(by omega) = Fk := (List.getElem?_eq_some_iff.mp hFk).2
          have hPk_eq : listToFinset n Fk = P (Fin.last k) := by
            rw [← hFk_eq]; exact hpath_eq (Fin.last k)
          change (Lit.eval σ ⟨reachVar n (k - 1) Fk, false⟩ || false) = true
          unfold Lit.eval
          rw [Bool.or_false, show σ (reachVar n (k - 1) Fk) =
            decide (C.ReachWithin (P 0) (k - 1) (listToFinset n Fk)) from
            canonicalAssign_reachVar C (P 0) (k - 1) hltFk, hPk_eq]
          have hnot := hP.shortest hk1
          simp [hnot]
  | ridgeSideEq1 T i =>
      simp only [ClauseRule.toClause?] at hcl
      split_ifs at hcl with hTsb
      cases hl1 : (sideLits n T)[i]? with
      | none => simp [hl1] at hcl
      | some l1 =>
          cases hl2 : (sideLits n T)[i + 1]? with
          | none => simp [hl1, hl2] at hcl
          | some l2 =>
              rw [hl1, hl2] at hcl
              obtain rfl := Option.some.inj hcl
              change (Lit.eval σ ⟨facVar T, false⟩ ||
                (l1.eval σ || (l2.neg.eval σ || false))) = true
              by_cases hFac : C.IsFacet (listToFinset n T)
              · have heq := sideLits_adj_eval_eq C (P 0) hTsb hFac hl1 hl2
                rw [Lit.eval_neg, ← heq]
                cases l1.eval σ <;> simp
              · have hf : Lit.eval σ ⟨facVar T, false⟩ = true := by
                  unfold Lit.eval
                  rw [show σ (facVar T) = decide (C.IsFacet (listToFinset n T)) from
                    canonicalAssign_facVar C (P 0) T]
                  simp [hFac]
                simp [hf]
  | ridgeSideEq2 T i =>
      simp only [ClauseRule.toClause?] at hcl
      split_ifs at hcl with hTsb
      cases hl1 : (sideLits n T)[i]? with
      | none => simp [hl1] at hcl
      | some l1 =>
          cases hl2 : (sideLits n T)[i + 1]? with
          | none => simp [hl1, hl2] at hcl
          | some l2 =>
              rw [hl1, hl2] at hcl
              obtain rfl := Option.some.inj hcl
              change (Lit.eval σ ⟨facVar T, false⟩ ||
                (l1.neg.eval σ || (l2.eval σ || false))) = true
              by_cases hFac : C.IsFacet (listToFinset n T)
              · have heq := sideLits_adj_eval_eq C (P 0) hTsb hFac hl1 hl2
                rw [Lit.eval_neg, ← heq]
                cases l1.eval σ <;> simp
              · have hf : Lit.eval σ ⟨facVar T, false⟩ = true := by
                  unfold Lit.eval
                  rw [show σ (facVar T) = decide (C.IsFacet (listToFinset n T)) from
                    canonicalAssign_facVar C (P 0) T]
                  simp [hFac]
                simp [hf]
  | ridgeSecondFacet Plist a =>
      simp only [ClauseRule.toClause?, Bool.and_eq_true] at hcl
      split_ifs at hcl with hcond
      obtain rfl := Option.some.inj hcl
      rcases hcond with ⟨hPsb, ha_in⟩
      obtain ⟨_, hpairP, hltP⟩ := isSortedBounded_props hPsb
      obtain ⟨hcardP, _⟩ := card_and_orderEmb_of_isSortedBounded hPsb
      have ha_mem : a ∈ Plist := List.contains_iff_mem.mp ha_in
      have ha_lt : a < n := hltP a ha_mem
      let a' : Fin n := ⟨a, ha_lt⟩
      have ha'_fs : a' ∈ listToFinset n Plist := by simp [listToFinset, a', ha_mem]
      rw [evalClause_cons]
      by_cases hFacP : C.IsFacet (listToFinset n Plist)
      · let Rfs := (listToFinset n Plist).erase a'
        have hR_card : Rfs.card = m := by
          dsimp [Rfs]
          rw [Finset.card_erase_of_mem ha'_fs, hcardP]
          omega
        have ha'_notR : a' ∉ Rfs := by simp [Rfs]
        have hins_eq : insert a' Rfs = listToFinset n Plist := Finset.insert_erase ha'_fs
        obtain ⟨w', hw'_not, hFacW⟩ :=
          C.ridge_in_second_facet hm hR_card ha'_notR (by rwa [hins_eq])
        rw [hins_eq] at hw'_not
        have hw_out : w'.val ∈ outsideList n Plist := by
          rw [mem_outsideList_iff]
          refine ⟨w'.isLt, fun hmem => hw'_not ?_⟩
          simp [listToFinset, hmem]
        have hW_fs : listToFinset n (insertSortedNat w'.val (Plist.erase a)) = insert w' Rfs := by
          rw [listToFinset_insertSortedNat w'.isLt,
            listToFinset_erase_of_nodup ha_lt (hpairP.imp ne_of_lt)]
        apply Bool.or_eq_true_iff.mpr
        right
        unfold evalClause
        rw [List.any_eq_true]
        refine ⟨⟨facVar (insertSortedNat w'.val (Plist.erase a)), true⟩,
          List.mem_map_of_mem hw_out, ?_⟩
        unfold Lit.eval
        rw [show σ (facVar (insertSortedNat w'.val (Plist.erase a))) =
          decide (C.IsFacet (listToFinset n (insertSortedNat w'.val (Plist.erase a)))) from
          canonicalAssign_facVar C (P 0) _, hW_fs]
        simp [hFacW]
      · apply Bool.or_eq_true_iff.mpr
        left
        unfold Lit.eval
        rw [show σ (facVar Plist) = decide (C.IsFacet (listToFinset n Plist)) from
          canonicalAssign_facVar C (P 0) Plist]
        simp [hFacP]
  | ridgeNoThree Rlist w1 w2 w3 =>
      simp only [ClauseRule.toClause?, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl
      split_ifs at hcl with hcond
      obtain rfl := Option.some.inj hcl
      rcases hcond with ⟨⟨⟨⟨hRsb, hw12, hw23, hw3n⟩, hw1_not⟩, hw2_not⟩, hw3_not⟩
      obtain ⟨hcardR, _⟩ := card_and_orderEmb_of_isSortedBounded hRsb
      let Rfs := listToFinset n Rlist
      let w1' : Fin n := ⟨w1, by omega⟩
      let w2' : Fin n := ⟨w2, by omega⟩
      let w3' : Fin n := ⟨w3, hw3n⟩
      have hw1_fs : w1' ∉ Rfs := by
        simp [Rfs, listToFinset] at hw1_not ⊢; exact hw1_not
      have hw2_fs : w2' ∉ Rfs := by
        simp [Rfs, listToFinset] at hw2_not ⊢; exact hw2_not
      have hw3_fs : w3' ∉ Rfs := by
        simp [Rfs, listToFinset] at hw3_not ⊢; exact hw3_not
      have h12 : w1' ≠ w2' := fun h => by have := congr_arg Fin.val h; dsimp [w1', w2'] at this; omega
      have h13 : w1' ≠ w3' := fun h => by have := congr_arg Fin.val h; dsimp [w1', w3'] at this; omega
      have h23 : w2' ≠ w3' := fun h => by have := congr_arg Fin.val h; dsimp [w2', w3'] at this; omega
      by_contra hnot_true
      simp only [Bool.not_eq_true, evalClause, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff] at hnot_true
      rcases hnot_true with ⟨hf1, hf2, hf3⟩
      unfold Lit.eval at hf1 hf2 hf3
      rw [show σ (facVar (insertSortedNat w1 Rlist)) =
          decide (C.IsFacet (listToFinset n (insertSortedNat w1 Rlist))) from
          canonicalAssign_facVar C (P 0) _,
        listToFinset_insertSortedNat (by omega)] at hf1
      rw [show σ (facVar (insertSortedNat w2 Rlist)) =
          decide (C.IsFacet (listToFinset n (insertSortedNat w2 Rlist))) from
          canonicalAssign_facVar C (P 0) _,
        listToFinset_insertSortedNat (by omega)] at hf2
      rw [show σ (facVar (insertSortedNat w3 Rlist)) =
          decide (C.IsFacet (listToFinset n (insertSortedNat w3 Rlist))) from
          canonicalAssign_facVar C (P 0) _,
        listToFinset_insertSortedNat hw3n] at hf3
      simp only [beq_false, Bool.not_eq_false', decide_eq_true_eq] at hf1 hf2 hf3
      exact C.no_three_facets_share_ridge hcardR hw1_fs hw2_fs hw3_fs h12 h13 h23 hf1 hf2 hf3

/-- Materialize a list of `ClauseRule`s, returning `none` if any rule fails validation. -/
def materializeRules (m n k : ℕ) (path : List (List ℕ)) : List ClauseRule → Option (List Clause)
  | [] => some []
  | r :: rs =>
      match r.toClause? m n k path, materializeRules m n k path rs with
      | some c, some cs => some (c :: cs)
      | _, _ => none

private lemma materializeRules_sound {m n k : ℕ} (C : UniformChirotope m n) (hm : m + 2 ≤ n)
    {P : Fin (k + 1) → Finset (Fin n)} (hP : C.IsDisjointFacetGeodesic P)
    (hpos : C.IsPosOrientedOn (P 0))
    {path : List (List ℕ)} (hpath_len : path.length = k + 1)
    (hpath_eq : ∀ s : Fin (k + 1), listToFinset n (path[s.val]'(by omega)) = P s) :
    ∀ {rules : List ClauseRule} {clauses : List Clause},
      materializeRules m n k path rules = some clauses →
      ∀ c ∈ clauses, evalClause (canonicalAssign C (P 0)) c = true
  | [], _, h, c, hc => by
      simp [materializeRules] at h
      subst h
      cases hc
  | r :: rs, _, h, c, hc => by
      simp only [materializeRules] at h
      cases hr : r.toClause? m n k path with
      | none => simp [hr] at h
      | some cr =>
          cases hrs : materializeRules m n k path rs with
          | none => simp [hr, hrs] at h
          | some crs =>
              rw [hr, hrs] at h
              obtain rfl := Option.some.inj h
              rcases List.mem_cons.mp hc with rfl | hcmem
              · exact ClauseRule.toClause?_sound C hm hP hpos hpath_len hpath_eq hr
              · exact materializeRules_sound C hm hP hpos hpath_len hpath_eq hrs c hcmem

/-- Pure-kernel boolean verifier for a trimmed RUP refutation of a single canonical path type. -/
def verifyPathRefutation (m n k : ℕ) (path : List (List ℕ))
    (rules : List ClauseRule) (steps : List (Clause × List ℕ)) : Bool :=
  match materializeRules m n k path rules with
  | none => false
  | some clauses => checkRUP clauses steps

/-- **Soundness of `verifyPathRefutation`**: if `verifyPathRefutation m n k path rules steps = true`
(`m + 2 ≤ n`), no uniform chirotope `C : UniformChirotope m n` admits an end-disjoint facet
geodesic represented by `path`. -/
theorem verifyPathRefutation_sound {m n k : ℕ} (hm : m + 2 ≤ n)
    {path : List (List ℕ)} {rules : List ClauseRule} {steps : List (Clause × List ℕ)}
    (hver : verifyPathRefutation m n k path rules steps = true)
    (hpath_len : path.length = k + 1)
    (C : UniformChirotope m n) {P : Fin (k + 1) → Finset (Fin n)}
    (hP : C.IsDisjointFacetGeodesic P)
    (hpath_eq : ∀ s : Fin (k + 1), listToFinset n (path[s.val]'(by omega)) = P s) :
    False := by
  obtain ⟨C', hP', hpos'⟩ := C.exists_posOriented_of_geodesic hP
  unfold verifyPathRefutation at hver
  cases hmat : materializeRules m n k path rules with
  | none => simp [hmat] at hver
  | some clauses =>
      rw [hmat] at hver
      exact checkRUP_sound hver (canonicalAssign C' (P 0))
        (materializeRules_sound C' hm hP' hpos' hpath_len hpath_eq hmat)

end TruthMines.FewFacetPolytopeDiameter
