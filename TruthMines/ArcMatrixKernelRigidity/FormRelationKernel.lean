import TruthMines.ArcMatrixKernelRigidity.ChowdhuryMatrix

/-!
# Relations among degree-`e` forms give left-kernel vectors of Chowdhury's matrix

Let `v : Fin m → Fin (r + 2) → K` be points of `PG(r + 1, K)` (so `k = r + 2`).  A *degree-`e`
form relation* is a vector `c : Fin m → K` with `∑ i, c i * F (v i) = 0` for every form `F` of
degree `e`; it suffices to ask this for products of `e` linear forms, since monomials are such
products (`IsFormRelation`).  Such relations exist exactly when the points fail to impose
independent conditions on degree-`e` forms (a Cayley–Bacharach configuration).

Every entry of Chowdhury's matrix `M_v^{↑e}` in the column `(S, U)` and the row `insert i S` is a
product over `u ∈ U` of a linear form in `v i` that vanishes on `S`, up to the sign
`(-1)^{e · #{s ∈ S : s < i}}`.  Hence:

* `formRelation_product_mem_chowdhuryLeftKernel`: for even `e > 0`, the product
  `C ↦ ∏_{j ∈ C} c j` of one relation is a left-kernel vector of `M_v^{↑e}`;
* `formRelation_minor_mem_chowdhuryLeftKernel`: for odd `e`, the maximal minor
  `C ↦ det (c a j)_{a < r + 1, j ∈ C}` of `r + 1` relations is a left-kernel vector.

No arc hypothesis and no assumption on the characteristic is needed.  So the left kernel of
`M_v^{↑e}` contains the image of `Sym^{k-1}` (even `e`) or `Λ^{k-1}` (odd `e`) of the space of
degree-`e` relations of the point set.
-/

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix

variable {K : Type*} [Field K]

/-- `c` is a linear relation among the values at the points `v i` of all products of `e` linear
forms (equivalently, of all forms of degree `e`). -/
def IsFormRelation {m n : ℕ} (v : Fin m → Fin n → K) (e : ℕ) (c : Fin m → K) : Prop :=
  ∀ w : Fin e → Fin n → K, ∑ i, c i * ∏ t, (∑ j, w t j * v i j) = 0

/-- Cofactor expansion along the first row: the determinant is a linear form in that row. -/
theorem det_cons_eq_sum_cofactor {n : ℕ} (x : Fin (n + 1) → K) (R : Fin n → Fin (n + 1) → K) :
    (Matrix.of (Fin.cons x R)).det =
      ∑ j : Fin (n + 1), ((-1 : K) ^ (j : ℕ) * (Matrix.of fun a b => R a (j.succAbove b)).det) *
        x j := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : (Matrix.of (Fin.cons x R)).submatrix Fin.succ j.succAbove =
      Matrix.of fun a b => R a (j.succAbove b) := by
    ext a b
    simp [Matrix.submatrix]
  rw [hsub]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

/-- The linear form `x ↦ det(x, v u, v S)` attached to a point `u` and an `r`-set `S`. -/
noncomputable def faceForm {m r : ℕ} (v : Fin m → Fin (r + 2) → K) {S : Finset (Fin m)}
    (hS : S.card = r) (u : Fin m) (x : Fin (r + 2) → K) : K :=
  (Matrix.of (Fin.cons x (Fin.cons (v u) fun j : Fin r => v (S.orderEmbOfFin hS j)))).det

theorem faceForm_eq_sum {m r : ℕ} (v : Fin m → Fin (r + 2) → K) {S : Finset (Fin m)}
    (hS : S.card = r) (u : Fin m) (x : Fin (r + 2) → K) :
    faceForm v hS u x =
      ∑ j : Fin (r + 2), ((-1 : K) ^ (j : ℕ) * (Matrix.of fun a b =>
        (Fin.cons (v u) fun j : Fin r => v (S.orderEmbOfFin hS j) :
          Fin (r + 1) → Fin (r + 2) → K) a (j.succAbove b)).det) * x j :=
  det_cons_eq_sum_cofactor x _

theorem faceForm_of_mem {m r : ℕ} (v : Fin m → Fin (r + 2) → K) {S : Finset (Fin m)}
    (hS : S.card = r) (u : Fin m) {s : Fin m} (hs : s ∈ S) :
    faceForm v hS u (v s) = 0 := by
  have hmem : s ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  obtain ⟨j, hj⟩ := hmem
  unfold faceForm
  refine Matrix.det_zero_of_row_eq (i := 0) (j := j.succ.succ) (Fin.succ_ne_zero _).symm ?_
  ext b
  simp [hj]

/-- Each entry of Chowdhury's matrix is, up to sign, the face form at the inserted point. -/
theorem detRow_insert_eq_faceForm {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    {S : Finset (Fin m)} (hS : S.card = r) (u : Fin m) {i : Fin m} (hi : i ∉ S) :
    detRow v u (insert i S) =
      -((-1 : K) ^ ((S.filter (· < i)).card) * faceForm v hS u (v i)) := by
  rw [detRow_insert v u hS hi, det_swap_first_two]
  unfold faceForm
  ring

/-- The product of the entries in column `(S, U)` and row `insert i S`. -/
theorem prod_detRow_insert {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    {S : Finset (Fin m)} (hS : S.card = r) (U : Finset (Fin m)) {i : Fin m} (hi : i ∉ S) :
    ∏ u ∈ U, detRow v u (insert i S) =
      (-(-1 : K) ^ ((S.filter (· < i)).card)) ^ U.card *
        ∏ u ∈ U, faceForm v hS u (v i) := by
  rw [Finset.prod_congr rfl fun u _ => detRow_insert_eq_faceForm v hS u hi]
  rw [Finset.prod_congr rfl fun u _ =>
    (show -((-1 : K) ^ ((S.filter (· < i)).card) * faceForm v hS u (v i)) =
      (-(-1 : K) ^ ((S.filter (· < i)).card)) * faceForm v hS u (v i) by ring)]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- A degree-`e` relation annihilates every product of `e` face forms, summed outside `S`. -/
theorem formRelation_sum_compl_faceForm {m r e : ℕ} (v : Fin m → Fin (r + 2) → K)
    {c : Fin m → K} (hc : IsFormRelation v e c) {S U : Finset (Fin m)}
    (hS : S.card = r) (hU : U.card = e) (he : 0 < e) :
    ∑ i ∈ Finset.univ \ S, c i * ∏ u ∈ U, faceForm v hS u (v i) = 0 := by
  have hall : ∑ i, c i * ∏ u ∈ U, faceForm v hS u (v i) = 0 := by
    have h := hc (fun (t : Fin e) (j : Fin (r + 2)) => (-1 : K) ^ (j : ℕ) * (Matrix.of fun a b =>
        (Fin.cons (v (U.orderEmbOfFin hU t)) fun j : Fin r => v (S.orderEmbOfFin hS j) :
          Fin (r + 1) → Fin (r + 2) → K) a (j.succAbove b)).det)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← prod_orderEmbOfFin hU (fun u => faceForm v hS u (v i))]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [faceForm_eq_sum]
  have hS0 : ∑ i ∈ S, c i * ∏ u ∈ U, faceForm v hS u (v i) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hUne : U.Nonempty := Finset.card_pos.mp (hU ▸ he)
    obtain ⟨u₀, hu₀⟩ := hUne
    rw [Finset.prod_eq_zero hu₀ (faceForm_of_mem v hS u₀ hs), mul_zero]
  have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i => c i * ∏ u ∈ U, faceForm v hS u (v i))
  rw [hS0, add_zero] at hsplit
  rw [hsplit, hall]

/-- **Even degree.** For even `e > 0` and any degree-`e` form relation `c` of the points `v`, the
product vector `C ↦ ∏_{j ∈ C} c j` lies in the left kernel of Chowdhury's matrix `M_v^{↑e}`. -/
theorem formRelation_product_mem_chowdhuryLeftKernel {m r e : ℕ}
    (v : Fin m → Fin (r + 2) → K) (he : Even e) (he0 : 0 < e) {c : Fin m → K}
    (hc : IsFormRelation v e c) :
    InChowdhuryLeftKernel v e (fun C => ∏ j ∈ C, c j) := by
  intro S U hS hU _
  have hterm : ∀ i ∈ Finset.univ \ S,
      (∏ j ∈ insert i S, c j) * ∏ u ∈ U, detRow v u (insert i S) =
        (∏ j ∈ S, c j) * (c i * ∏ u ∈ U, faceForm v hS u (v i)) := by
    intro i hi
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    rw [Finset.prod_insert hiS, prod_detRow_insert v hS U hiS, hU]
    have hsign : (-(-1 : K) ^ ((S.filter (· < i)).card)) ^ e = 1 := by
      rw [Even.neg_pow he, ← pow_mul, mul_comm, pow_mul, Even.neg_one_pow he, one_pow]
    rw [hsign]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    formRelation_sum_compl_faceForm v hc hS hU he0, mul_zero]

/-- The maximal minor of the relation matrix `(c a j)` on the columns `j ∈ C`. -/
noncomputable def relationMinor {m r : ℕ} (c : Fin (r + 1) → Fin m → K)
    (C : Finset (Fin m)) : K :=
  if hC : C.card = r + 1 then
    (Matrix.of fun (j : Fin (r + 1)) (a : Fin (r + 1)) => c a (C.orderEmbOfFin hC j)).det
  else 0

theorem relationMinor_insert {m r : ℕ} (c : Fin (r + 1) → Fin m → K)
    {S : Finset (Fin m)} (hS : S.card = r) {i : Fin m} (hi : i ∉ S) :
    relationMinor c (insert i S) =
      (-1 : K) ^ ((S.filter (· < i)).card) *
        ∑ a : Fin (r + 1), ((-1 : K) ^ (a : ℕ) * (Matrix.of fun (j : Fin r) (b : Fin r) =>
          c (a.succAbove b) (S.orderEmbOfFin hS j)).det) * c a i := by
  have hC : (insert i S).card = r + 1 := by
    rw [Finset.card_insert_of_notMem hi, hS]
  simp only [relationMinor, dif_pos hC]
  have hemb := orderEmbOfFin_insert hS hi hC
  dsimp only at hemb
  set p : Fin (r + 1) :=
    ⟨(S.filter (· < i)).card, by
      have := Finset.card_le_card (Finset.filter_subset (· < i) S); omega⟩ with hp
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun j a => c a ((insert i S).orderEmbOfFin hC j)
  have hrows : Matrix.of (Fin.cons (M p) fun j : Fin r => M (p.succAbove j)) =
      Matrix.of (Fin.cons (fun a => c a i) fun j a => c a (S.orderEmbOfFin hS j)) := by
    ext t a
    refine Fin.cases ?_ (fun j => ?_) t
    · simp only [M, Matrix.of_apply, Fin.cons_zero]
      rw [hemb]
      simp [Fin.insertNth_apply_same]
    · simp only [M, Matrix.of_apply, Fin.cons_succ]
      rw [hemb]
      simp [Fin.insertNth_apply_succAbove]
  have hdet := det_cons_succAbove M p
  rw [hrows, det_cons_eq_sum_cofactor] at hdet
  have hpow : (-1 : K) ^ (p : ℕ) * (-1 : K) ^ (p : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  change M.det = _
  have hpv : (p : ℕ) = (S.filter (· < i)).card := rfl
  rw [← hpv]
  calc M.det = ((-1 : K) ^ (p : ℕ) * (-1 : K) ^ (p : ℕ)) * M.det := by rw [hpow, one_mul]
    _ = (-1 : K) ^ (p : ℕ) * ((-1 : K) ^ (p : ℕ) * M.det) := by ring
    _ = _ := by rw [← hdet]

/-- **Odd degree.** For odd `e` and any `r + 1` degree-`e` form relations `c a` of the points
`v : Fin m → Fin (r + 2) → K`, the maximal-minor vector `C ↦ det (c a j)_{a, j ∈ C}` lies in the
left kernel of Chowdhury's matrix `M_v^{↑e}`. -/
theorem formRelation_minor_mem_chowdhuryLeftKernel {m r e : ℕ}
    (v : Fin m → Fin (r + 2) → K) (he : Odd e) {c : Fin (r + 1) → Fin m → K}
    (hc : ∀ a, IsFormRelation v e (c a)) :
    InChowdhuryLeftKernel v e (relationMinor c) := by
  intro S U hS hU _
  have he0 : 0 < e := he.pos
  set W : Fin (r + 1) → K := fun (a : Fin (r + 1)) => (-1 : K) ^ (a : ℕ) * (Matrix.of fun (j : Fin r) (b : Fin r) =>
    c (a.succAbove b) (S.orderEmbOfFin hS j)).det with hW
  have hterm : ∀ i ∈ Finset.univ \ S,
      relationMinor c (insert i S) * ∏ u ∈ U, detRow v u (insert i S) =
        -∑ a, W a * (c a i * ∏ u ∈ U, faceForm v hS u (v i)) := by
    intro i hi
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    rw [relationMinor_insert c hS hiS, prod_detRow_insert v hS U hiS, hU]
    set n := (S.filter (· < i)).card
    have hsign : (-(-1 : K) ^ n) ^ e = -(-1 : K) ^ n := by
      rw [Odd.neg_pow he, ← pow_mul, mul_comm, pow_mul, Odd.neg_one_pow he]
    have hsq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsign, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hW]
    linear_combination (-( (-1 : K) ^ (a : ℕ) * (Matrix.of fun j b =>
      c (a.succAbove b) (S.orderEmbOfFin hS j)).det * c a i *
        ∏ u ∈ U, faceForm v hS u (v i))) * hsq
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
  have hzero : ∀ a, ∑ i ∈ Finset.univ \ S, W a * (c a i * ∏ u ∈ U, faceForm v hS u (v i)) = 0 := by
    intro a
    rw [← Finset.mul_sum, formRelation_sum_compl_faceForm v (hc a) hS hU he0, mul_zero]
  simp [hzero]


section ArcsImposeIndependentConditions

/-- An arc separates each of its points from the others by `e` hyperplanes through points of the
arc when `r + 2 ≤ m ≤ e (r + 1) + 1`. Thus the only degree-`e` form relation of such an arc is
zero (the points impose independent conditions on forms of degree `e`). -/
theorem formRelation_eq_zero_of_isArc {m r e : ℕ} (v : Fin m → Fin (r + 2) → K)
    (hv : IsArc v) (hmr : r + 2 ≤ m) (hm : m ≤ e * (r + 1) + 1) {c : Fin m → K}
    (hc : IsFormRelation v e c) : c = 0 := by
  funext i
  -- rank of `j ≠ i` among the points other than `i`, and its group
  let ρ : Fin m → ℕ := fun j => if (j : ℕ) < i then j else j - 1
  let grp : Fin m → ℕ := fun j => ρ j / (r + 1)
  have hρlt : ∀ j : Fin m, ρ j < e * (r + 1) := by
    intro j
    have := j.isLt
    simp only [ρ]
    split_ifs with h <;> omega
  have hρinj : ∀ j j' : Fin m, j ≠ i → j' ≠ i → ρ j = ρ j' → j = j' := by
    intro j j' hj hj' h
    have hj2 : (j : ℕ) ≠ i := fun h' => hj (Fin.ext h')
    have hj2' : (j' : ℕ) ≠ i := fun h' => hj' (Fin.ext h')
    simp only [ρ] at h
    apply Fin.ext
    split_ifs at h <;> omega
  -- the group `t` of points other than `i`
  let G : Fin e → Finset (Fin m) := fun t =>
    (Finset.univ.erase i).filter (fun j => grp j = t)
  have hGcard : ∀ t, (G t).card ≤ r + 1 := by
    intro t
    have hinj : Set.InjOn (fun j : Fin m => (⟨ρ j % (r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (r + 1)))
        (G t : Set (Fin m)) := by
      intro j hj j' hj' h
      simp only [G, Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq] at hj hj'
      simp only [Fin.mk.injEq] at h
      refine hρinj j j' hj.1 hj'.1 ?_
      have h1 := Nat.div_add_mod (ρ j) (r + 1)
      have h2 := Nat.div_add_mod (ρ j') (r + 1)
      have hg : ρ j / (r + 1) = ρ j' / (r + 1) := by
        have := hj.2; have := hj'.2; simp only [grp] at *; omega
      rw [← h1, ← h2, hg, h]
    simpa using Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  have hErase : r + 1 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hT : ∀ t, ∃ T : Finset (Fin m), G t ⊆ T ∧ T ⊆ Finset.univ.erase i ∧ T.card = r + 1 :=
    fun t => Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) (hGcard t) hErase
  choose T hGT hTi hTc using hT
  -- the separating linear forms
  let ℓ : Fin e → (Fin (r + 2) → K) → K := fun t x =>
    (Matrix.of (Fin.cons x fun j : Fin (r + 1) => v ((T t).orderEmbOfFin (hTc t) j))).det
  have hℓ_sum : ∀ t x, ℓ t x = ∑ j : Fin (r + 2), ((-1 : K) ^ (j : ℕ) * (Matrix.of fun a b =>
      v ((T t).orderEmbOfFin (hTc t) a) (j.succAbove b)).det) * x j := by
    intro t x
    exact det_cons_eq_sum_cofactor x _
  have hℓ_zero : ∀ t, ∀ j ∈ T t, ℓ t (v j) = 0 := by
    intro t j hj
    have hmem : j ∈ Set.range ((T t).orderEmbOfFin (hTc t)) := by
      rw [Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨a, ha⟩ := hmem
    refine Matrix.det_zero_of_row_eq (i := 0) (j := a.succ) (Fin.succ_ne_zero _).symm ?_
    ext b
    simp [ha]
  have hℓ_ne : ∀ t, ℓ t (v i) ≠ 0 := by
    intro t
    have hiT : i ∉ T t := fun h => by simpa using hTi t h
    have hidx : Function.Injective
        (Fin.cons i (fun j : Fin (r + 1) => (T t).orderEmbOfFin (hTc t) j) : Fin (r + 2) → Fin m) := by
      rw [Fin.cons_injective_iff]
      refine ⟨?_, ((T t).orderEmbOfFin (hTc t)).injective⟩
      rintro ⟨a, ha⟩
      exact hiT (ha ▸ Finset.orderEmbOfFin_mem _ _ a)
    have h := hv _ hidx
    have heq : (Matrix.of fun s => v ((Fin.cons i (fun j : Fin (r + 1) =>
        (T t).orderEmbOfFin (hTc t) j) : Fin (r + 2) → Fin m) s)) =
        Matrix.of (Fin.cons (v i) fun j : Fin (r + 1) => v ((T t).orderEmbOfFin (hTc t) j)) := by
      ext s b
      refine Fin.cases rfl (fun _ => rfl) s
    rwa [heq] at h
  -- every other point is killed by the form of its group
  have hprod_zero : ∀ j, j ≠ i → ∏ t, ℓ t (v j) = 0 := by
    intro j hj
    have hgrp : grp j < e := by
      simp only [grp]
      exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hρlt j)
    refine Finset.prod_eq_zero (i := ⟨grp j, hgrp⟩) (Finset.mem_univ _) (hℓ_zero _ j ?_)
    apply hGT
    simp [G, hj]
  have h := hc (fun (t : Fin e) (j : Fin (r + 2)) => (-1 : K) ^ (j : ℕ) * (Matrix.of fun a b =>
      v ((T t).orderEmbOfFin (hTc t) a) (j.succAbove b)).det)
  have h' : ∑ j, c j * ∏ t, ℓ t (v j) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hℓ_sum]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hprod_zero j hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h)] at h'
  rcases mul_eq_zero.mp h' with h0 | h0
  · simpa using h0
  · exact absurd h0 (Finset.prod_ne_zero_iff.mpr fun t _ => hℓ_ne t)

/-- At the `H4*` level (`k = r + 2 ≥ 6`, `e = k - 4`, `m = 3k - 7`) every arc imposes independent
conditions on forms of degree `e`, so its only degree-`e` form relation is zero. -/
theorem formRelation_eq_zero_at_h4star_level {r : ℕ} (hr : 4 ≤ r)
    (v : Fin (3 * r - 1) → Fin (r + 2) → K) (hv : IsArc v) {c : Fin (3 * r - 1) → K}
    (hc : IsFormRelation v (r - 2) c) : c = 0 := by
  refine formRelation_eq_zero_of_isArc v hv (by omega) ?_ hc
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  have : 3 * (s + 4) - 1 = 3 * s + 11 := by omega
  rw [this, show s + 4 - 2 = s + 2 by omega]
  nlinarith

/-- One projection below the `H4*` level (`k' = r + 2 ≥ 6`, `e = k' - 3`, `m = 3k' - 5`) the
same holds once `k' ≥ 6`, i.e. for parents of dimension `k ≥ 7`. -/
theorem formRelation_eq_zero_at_projected_h4star_level {r : ℕ} (hr : 4 ≤ r)
    (v : Fin (3 * r + 1) → Fin (r + 2) → K) (hv : IsArc v) {c : Fin (3 * r + 1) → K}
    (hc : IsFormRelation v (r - 1) c) : c = 0 := by
  refine formRelation_eq_zero_of_isArc v hv (by omega) ?_ hc
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  rw [show s + 4 - 1 = s + 3 by omega]
  nlinarith

end ArcsImposeIndependentConditions

end TruthMines.ArcMatrixKernelRigidity
