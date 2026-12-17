import TruthMines.UnconditionalPrimeGaps.KroneckerPolyMul

/-!
# Two-Level Balanced-Tree Kronecker 2D Matrix Convolution and Correlation

Extends the Peano-free 1D balanced-tree Kronecker packer (`KroneckerPolyMul`) to 2D matrices via
row-then-matrix two-level packing (`List (List ℕ)` $\to$ `List ℕ` $\to$ `ℕ`), keeping every
intermediate list length $\le 2^d$ (`512` at `d = 9`, `1,024` at `d = 10`) so Lean's kernel C++
list helpers never hit deep recursion while delegating the 2D convolution to native GMP `Nat.mul`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Reference 2D Non-Negative Matrix Convolution and `getD` Algebra -/

def matAddNat : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], B => B
  | A, [] => A
  | r :: rs, s :: ss => vecAddNat r s :: matAddNat rs ss

def polyMul2DNat : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], _ => []
  | r :: rs, B => matAddNat (B.map (polyMulNat r ·)) ([] :: polyMul2DNat rs B)

def matSumNat : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => sListSumNat r + matSumNat rs

def maxRowLenNat : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => max r.length (maxRowLenNat rs)

lemma row_len_le_maxRowLenNat :
    ∀ {r : List ℕ} {M : List (List ℕ)}, r ∈ M → r.length ≤ maxRowLenNat M
  | _, [], h => nomatch h
  | r, x :: xs, h => by
      simp only [maxRowLenNat]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (row_len_le_maxRowLenNat hmem) (Nat.le_max_right _ _)

lemma map_packNat_matAddNat (Bcol : ℕ) :
    ∀ (X Y : List (List ℕ)),
      (matAddNat X Y).map (packNat Bcol) = vecAddNat (X.map (packNat Bcol)) (Y.map (packNat Bcol))
  | [], Y => by simp [matAddNat, vecAddNat]
  | _ :: _, [] => by simp [matAddNat, vecAddNat]
  | r :: rs, s :: ss => by
      simp [matAddNat, vecAddNat, packNat_vecAddNat, map_packNat_matAddNat Bcol rs ss]

lemma map_packNat_map_polyMulNat (Bcol : ℕ) (r : List ℕ) :
    ∀ (B : List (List ℕ)),
      (B.map (polyMulNat r ·)).map (packNat Bcol) =
        (B.map (packNat Bcol)).map (packNat Bcol r * ·)
  | [] => rfl
  | s :: ss => by
      simp only [List.map_cons, packNat_polyMulNat, map_packNat_map_polyMulNat Bcol r ss]

lemma map_packNat_polyMul2DNat (Bcol : ℕ) :
    ∀ (A B : List (List ℕ)),
      (polyMul2DNat A B).map (packNat Bcol) =
        polyMulNat (A.map (packNat Bcol)) (B.map (packNat Bcol))
  | [], _ => rfl
  | r :: rs, B => by
      simp only [polyMul2DNat, map_packNat_matAddNat, map_packNat_map_polyMulNat,
        List.map_cons, packNat, map_packNat_polyMul2DNat Bcol rs B]
      rfl

lemma matSumNat_matAddNat :
    ∀ (X Y : List (List ℕ)), matSumNat (matAddNat X Y) = matSumNat X + matSumNat Y
  | [], Y => by simp [matAddNat, matSumNat]
  | _ :: _, [] => by simp [matAddNat, matSumNat]
  | r :: rs, s :: ss => by
      simp only [matAddNat, matSumNat, sListSumNat_vecAddNat, matSumNat_matAddNat rs ss]
      omega

lemma matSumNat_map_polyMulNat (r : List ℕ) :
    ∀ (B : List (List ℕ)), matSumNat (B.map (polyMulNat r ·)) = sListSumNat r * matSumNat B
  | [] => by simp [matSumNat]
  | s :: ss => by
      simp only [List.map_cons, matSumNat, sListSumNat_polyMulNat, matSumNat_map_polyMulNat r ss]
      ring

lemma matSumNat_polyMul2DNat :
    ∀ (A B : List (List ℕ)), matSumNat (polyMul2DNat A B) = matSumNat A * matSumNat B
  | [], _ => by simp [polyMul2DNat, matSumNat]
  | r :: rs, B => by
      simp only [polyMul2DNat, matSumNat_matAddNat, matSumNat_map_polyMulNat, matSumNat,
        sListSumNat, zero_add, matSumNat_polyMul2DNat rs B]
      ring

lemma le_matSumNat_of_mem_mem :
    ∀ {M : List (List ℕ)} {r : List ℕ} {c : ℕ}, r ∈ M → c ∈ r → c ≤ matSumNat M
  | [], _, _, hr, _ => nomatch hr
  | x :: xs, r, c, hr, hc => by
      simp only [matSumNat]
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact Nat.le_trans (le_sListSumNat_of_mem hc) (Nat.le_add_right _ _)
      · exact Nat.le_trans (le_matSumNat_of_mem_mem hmem hc) (Nat.le_add_left _ _)

lemma length_matAddNat :
    ∀ (X Y : List (List ℕ)), (matAddNat X Y).length = max X.length Y.length
  | [], Y => by simp [matAddNat]
  | _ :: _, [] => by simp [matAddNat]
  | _ :: rs, _ :: ss => by simp [matAddNat, length_matAddNat rs ss]

lemma length_polyMul2DNat_le :
    ∀ (A B : List (List ℕ)), (polyMul2DNat A B).length ≤ A.length + B.length
  | [], _ => by simp [polyMul2DNat]
  | r :: rs, B => by
      have ih := length_polyMul2DNat_le rs B
      simp only [polyMul2DNat, length_matAddNat, List.length_map, List.length_cons]
      omega

lemma row_len_vecAddNat_le {u v : List ℕ} {L : ℕ} (hu : u.length ≤ L) (hv : v.length ≤ L) :
    (vecAddNat u v).length ≤ L := by
  rw [length_vecAddNat]; exact max_le hu hv

lemma row_len_polyMulNat_le :
    ∀ (u v : List ℕ), (polyMulNat u v).length ≤ u.length + v.length
  | [], _ => by simp [polyMulNat]
  | x :: xs, v => by
      have ih := row_len_polyMulNat_le xs v
      simp only [polyMulNat, length_vecAddNat, List.length_map, List.length_cons]
      omega

lemma row_len_matAddNat_le {L : ℕ} :
    ∀ {X Y : List (List ℕ)},
      (∀ r ∈ X, r.length ≤ L) → (∀ r ∈ Y, r.length ≤ L) →
        ∀ r ∈ matAddNat X Y, r.length ≤ L
  | [], Y, _, hY, r, hr => hY r hr
  | X, [], hX, _, r, hr => by
      cases X with
      | nil => nomatch hr
      | cons x xs => exact hX r hr
  | x :: xs, y :: ys, hX, hY, r, hr => by
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact row_len_vecAddNat_le (hX x List.mem_cons_self) (hY y List.mem_cons_self)
      · exact row_len_matAddNat_le
          (fun a ha => hX a (List.mem_cons_of_mem _ ha))
          (fun b hb => hY b (List.mem_cons_of_mem _ hb)) r hmem

lemma row_len_polyMul2DNat_le :
    ∀ (A B : List (List ℕ)) {r : List ℕ},
      r ∈ polyMul2DNat A B → r.length ≤ maxRowLenNat A + maxRowLenNat B
  | [], _, _, hr => nomatch hr
  | a :: as, B, r, hr => by
      simp only [polyMul2DNat] at hr
      refine row_len_matAddNat_le ?_ ?_ r hr
      · intro w hw
        rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
        calc (polyMulNat a b).length
            ≤ a.length + b.length := row_len_polyMulNat_le a b
          _ ≤ maxRowLenNat (a :: as) + maxRowLenNat B :=
              Nat.add_le_add (Nat.le_max_left _ _) (row_len_le_maxRowLenNat hb)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · simp
        · calc w.length
              ≤ maxRowLenNat as + maxRowLenNat B := row_len_polyMul2DNat_le as B hmem
            _ ≤ maxRowLenNat (a :: as) + maxRowLenNat B :=
                Nat.add_le_add_right (Nat.le_max_right _ _) _

/-! ## Section 2: `getD` Specification and Guarded 2-Level 2D Non-Negative Kronecker Convolution -/

private lemma getD_vecAddNat :
    ∀ (u v : List ℕ) (k : ℕ), (vecAddNat u v).getD k 0 = u.getD k 0 + v.getD k 0
  | [], v, k => by simp [vecAddNat]
  | x :: xs, [], 0 => by simp [vecAddNat]
  | x :: xs, [], k + 1 => by simp [vecAddNat]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, k + 1 => getD_vecAddNat xs ys k

private lemma getD_map_mulNat (a : ℕ) :
    ∀ (v : List ℕ) (k : ℕ), (v.map (a * ·)).getD k 0 = a * v.getD k 0
  | [], _ => by simp
  | y :: ys, 0 => rfl
  | y :: ys, k + 1 => getD_map_mulNat a ys k

private lemma getD_replicate_nat_zero : ∀ (m l : ℕ), (List.replicate m 0).getD l 0 = 0
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | m + 1, l + 1 => getD_replicate_nat_zero m l

lemma getD_le_sListSumNat : ∀ (r : List ℕ) (l : ℕ), r.getD l 0 ≤ sListSumNat r
  | [], l => by cases l <;> simp [sListSumNat]
  | x :: xs, 0 => Nat.le_add_right x (sListSumNat xs)
  | x :: xs, l + 1 => Nat.le_trans (getD_le_sListSumNat xs l) (Nat.le_add_left _ x)

lemma getD_le_matSumNat : ∀ (M : List (List ℕ)) (k l : ℕ), (M.getD k []).getD l 0 ≤ matSumNat M
  | [], k, l => by cases k <;> cases l <;> simp [matSumNat]
  | r :: rs, 0, l => Nat.le_trans (getD_le_sListSumNat r l) (Nat.le_add_right _ _)
  | r :: rs, k + 1, l => Nat.le_trans (getD_le_matSumNat rs k l) (Nat.le_add_left _ _)

lemma getD_polyMulNat :
    ∀ (u v : List ℕ) (k : ℕ),
      (polyMulNat u v).getD k 0 =
        ∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0
  | [], _, k => by
      have h0 : ∀ i, ([] : List ℕ).getD i 0 = 0 := fun i => by cases i <;> rfl
      simp only [polyMulNat, h0, zero_mul, Finset.sum_const_zero]
  | x :: xs, v, 0 => by
      simp only [polyMulNat, getD_vecAddNat, getD_map_mulNat]
      rw [Finset.sum_range_one]
      change x * v.getD 0 0 + 0 = x * v.getD 0 0
      omega
  | x :: xs, v, k + 1 => by
      simp only [polyMulNat, getD_vecAddNat, getD_map_mulNat]
      have h0 : ((0 :: polyMulNat xs v : List ℕ)).getD (k + 1) 0 = (polyMulNat xs v).getD k 0 := rfl
      rw [h0, getD_polyMulNat xs v k, Finset.sum_range_succ' _ (k + 1), add_comm]
      refine congrArg₂ (· + · : ℕ → ℕ → ℕ) ?_ rfl
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]; rfl

private lemma getD_matAddNat :
    ∀ (X Y : List (List ℕ)) (i j : ℕ),
      ((matAddNat X Y).getD i []).getD j 0 =
        (X.getD i []).getD j 0 + (Y.getD i []).getD j 0
  | [], Y, i, j => by
      have hnil : (([] : List (List ℕ)).getD i []).getD j 0 = 0 := by
        cases i <;> cases j <;> rfl
      dsimp only [matAddNat]; rw [hnil, zero_add]
  | r :: rs, [], i, j => by
      have hnil : (([] : List (List ℕ)).getD i []).getD j 0 = 0 := by
        cases i <;> cases j <;> rfl
      dsimp only [matAddNat]; rw [hnil, add_zero]
  | r :: rs, s :: ss, 0, j => getD_vecAddNat r s j
  | r :: rs, s :: ss, i + 1, j => getD_matAddNat rs ss i j

private lemma getD_map_polyMulNat (r : List ℕ) :
    ∀ (B : List (List ℕ)) (i j : ℕ),
      ((B.map (polyMulNat r ·)).getD i []).getD j 0 = (polyMulNat r (B.getD i [])).getD j 0
  | [], i, j => by
      have h1 : (([] : List (List ℕ)).getD i []) = [] := by cases i <;> rfl
      rw [h1]
      have h2 : polyMulNat r [] = List.replicate r.length 0 := by
        induction r with
        | nil => rfl
        | cons x xs ih => simp [polyMulNat, vecAddNat, ih, List.replicate_succ]
      rw [h2, getD_replicate_nat_zero]
      cases i <;> cases j <;> rfl
  | _ :: _, 0, _ => rfl
  | _ :: bs, i + 1, j => getD_map_polyMulNat r bs i j

lemma getD_polyMul2DNat :
    ∀ (A B : List (List ℕ)) (k l : ℕ),
      ((polyMul2DNat A B).getD k []).getD l 0 =
        ∑ i ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (l + 1),
            (A.getD i []).getD j 0 * (B.getD (k - i) []).getD (l - j) 0
  | [], _, k, l => by
      have hnil : ∀ i j, (([] : List (List ℕ)).getD i []).getD j 0 = 0 := by
        intro i j; cases i <;> cases j <;> rfl
      simp only [polyMul2DNat, hnil, zero_mul, Finset.sum_const_zero]
  | r :: rs, B, 0, l => by
      have hnil0 : (([] : List ℕ).getD l 0) = 0 := by cases l <;> rfl
      simp only [polyMul2DNat, getD_matAddNat, getD_map_polyMulNat, getD_polyMulNat]
      rw [Finset.sum_range_one]
      change (∑ j ∈ Finset.range (l + 1), r.getD j 0 * (B.getD 0 []).getD (l - j) 0) +
        ([] : List ℕ).getD l 0 = _
      rw [hnil0, add_zero]; rfl
  | r :: rs, B, k + 1, l => by
      simp only [polyMul2DNat, getD_matAddNat, getD_map_polyMulNat]
      have hcons : (([] :: polyMul2DNat rs B).getD (k + 1) []).getD l 0 =
          ((polyMul2DNat rs B).getD k []).getD l 0 := rfl
      rw [hcons, getD_polyMul2DNat rs B k l, getD_polyMulNat,
        Finset.sum_range_succ' _ (k + 1), add_comm]
      refine congrArg₂ (· + · : ℕ → ℕ → ℕ) ?_ rfl
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]; rfl

def forceMatNat (M : List (List ℕ)) : Option (List (List ℕ)) :=
  match M with
  | [] => some []
  | r :: rs =>
      optBind (forceNatBList r) none fun r' =>
      optBind (forceMatNat rs) none fun rs' =>
      some (r' :: rs')

@[simp] lemma forceMatNat_eq : ∀ (M : List (List ℕ)), forceMatNat M = some M
  | [] => rfl
  | r :: rs => by simp [forceMatNat, forceNatBList_eq, optBind_some, forceMatNat_eq rs]

def fastConv2DNatGuarded (capRow capCol Bcol : ℕ) (colPows rowPows : List ℕ)
    (A B : List (List ℕ)) : List (List ℕ) :=
  let bound := matSumNat A * matSumNat B
  if bound == 0 then
    []
  else
    let outRows := A.length + B.length
    let outCols := maxRowLenNat A + maxRowLenNat B
    if Nat.ble outRows capRow && Nat.ble outCols capCol && Nat.ble (bound + 1) Bcol then
      optBind (forceNatBList (A.map (fun r => (treePack colPows r).1))) [] fun rowsA =>
      optBind (forceNatBList (B.map (fun r => (treePack colPows r).1))) [] fun rowsB =>
      optBind (forceNatB (treePack rowPows rowsA).1) [] fun pA =>
      optBind (forceNatB (treePack rowPows rowsB).1) [] fun pB =>
      optBind (forceNatB (pA * pB)) [] fun prod =>
      let uRows := (treeUnpack rowPows prod []).take outRows
      optBind (forceMatNat (uRows.map (fun z => (treeUnpack colPows z []).take outCols))) [] fun res =>
      res
    else
      polyMul2DNat A B

private lemma getD_append_replicate_zero :
    ∀ (w : List ℕ) (m l : ℕ), (w ++ List.replicate m 0).getD l 0 = w.getD l 0
  | [], m, l => by
      rw [List.nil_append, getD_replicate_nat_zero]
      cases l <;> rfl
  | _ :: _, _, 0 => rfl
  | _ :: ws, m, l + 1 => getD_append_replicate_zero ws m l

private lemma getD_of_ge_len_nat :
    ∀ (w : List ℕ) (l : ℕ), w.length ≤ l → w.getD l 0 = 0
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: ws, l + 1, h => getD_of_ge_len_nat ws l (by simp at h; omega)

private lemma getD_take_nat :
    ∀ (w : List ℕ) (n l : ℕ), (w.take n).getD l 0 = if l < n then w.getD l 0 else 0
  | [], _, l => by
      have h0 : ([] : List ℕ).getD l 0 = 0 := by cases l <;> rfl
      rw [List.take_nil, h0]; split_ifs <;> rfl
  | _ :: _, 0, 0 => rfl
  | _ :: _, 0, _ + 1 => rfl
  | _ :: _, _ + 1, 0 => by simp
  | _ :: ws, n + 1, l + 1 => by
      have ih := getD_take_nat ws n l
      have hcond : (l + 1 < n + 1) ↔ (l < n) := by omega
      change (ws.take n).getD l 0 = if l + 1 < n + 1 then ws.getD l 0 else 0
      rw [ih]
      by_cases hln : l < n
      · have hln1 : l + 1 < n + 1 := hcond.mpr hln
        simp only [hln, hln1, ↓reduceIte]
      · have hln1 : ¬(l + 1 < n + 1) := mt hcond.mp hln
        simp only [hln, hln1, ↓reduceIte]

private lemma getD_take_append_pad_eq {w : List ℕ} {outCols padLen : ℕ}
    (hw : w.length ≤ outCols) (l : ℕ) :
    ((w ++ List.replicate padLen 0).take outCols).getD l 0 = w.getD l 0 := by
  rw [getD_take_nat]
  by_cases hlt : l < outCols
  · simp only [hlt, ↓reduceIte, getD_append_replicate_zero]
  · simp only [hlt, ↓reduceIte, getD_of_ge_len_nat w l (by omega)]

private lemma getD_map_mat (f : List ℕ → List ℕ) {l : ℕ} (hf : (f []).getD l 0 = 0) :
    ∀ (L : List (List ℕ)) (k : ℕ), ((L.map f).getD k []).getD l 0 = (f (L.getD k [])).getD l 0
  | [], k => by
      have h1 : ([] : List (List ℕ)).getD k [] = [] := by cases k <;> rfl
      rw [List.map_nil, h1, hf]
      cases k <;> cases l <;> rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => getD_map_mat f hf xs k

private lemma getD_append_replicate_nil :
    ∀ (W : List (List ℕ)) (m k : ℕ), (W ++ List.replicate m ([] : List ℕ)).getD k [] = W.getD k []
  | [], 0, k => by cases k <;> rfl
  | [], _ + 1, 0 => rfl
  | [], m + 1, k + 1 => by
      have ih := getD_append_replicate_nil [] m k
      rw [List.nil_append] at ih ⊢
      exact ih
  | _ :: _, _, 0 => rfl
  | _ :: ws, m, k + 1 => getD_append_replicate_nil ws m k

private lemma getD_of_ge_len_mat :
    ∀ (W : List (List ℕ)) (k : ℕ), W.length ≤ k → W.getD k [] = []
  | [], k, _ => by cases k <;> rfl
  | _ :: _, 0, h => by simp at h
  | _ :: ws, k + 1, h => getD_of_ge_len_mat ws k (by simp at h; omega)

private lemma getD_take_mat :
    ∀ (L : List (List ℕ)) (n k : ℕ), (L.take n).getD k [] = if k < n then L.getD k [] else []
  | [], _, k => by
      have h0 : ([] : List (List ℕ)).getD k [] = [] := by cases k <;> rfl
      rw [List.take_nil, h0]; split_ifs <;> rfl
  | _ :: _, 0, 0 => rfl
  | _ :: _, 0, _ + 1 => rfl
  | _ :: _, _ + 1, 0 => by simp
  | _ :: ws, n + 1, k + 1 => by
      have ih := getD_take_mat ws n k
      have hcond : (k + 1 < n + 1) ↔ (k < n) := by omega
      change (ws.take n).getD k [] = if k + 1 < n + 1 then ws.getD k [] else []
      rw [ih]
      by_cases hkn : k < n
      · have hkn1 : k + 1 < n + 1 := hcond.mpr hkn
        simp only [hkn, hkn1, ↓reduceIte]
      · have hkn1 : ¬(k + 1 < n + 1) := mt hcond.mp hkn
        simp only [hkn, hkn1, ↓reduceIte]

private lemma row_len_getD_le {outCols : ℕ} :
    ∀ (W : List (List ℕ)), (∀ w ∈ W, w.length ≤ outCols) → ∀ (k : ℕ), (W.getD k []).length ≤ outCols
  | [], _, k => by cases k <;> simp
  | w :: _, hW, 0 => hW w List.mem_cons_self
  | _ :: ws, hW, k + 1 => row_len_getD_le ws (fun a ha => hW a (List.mem_cons_of_mem _ ha)) k

private lemma unpack_row_eq {dCol Bcol : ℕ} {w : List ℕ}
    (hw_len : w.length ≤ 2 ^ dCol) (hw_lt : ∀ c ∈ w, c < Bcol) (hB_pos : 0 < Bcol) :
    treeUnpack (specTreePows dCol Bcol) (packNat Bcol w) [] =
      w ++ List.replicate (2 ^ dCol - w.length) 0 := by
  set pad := List.replicate (2 ^ dCol - w.length) 0
  have hpack : packNat Bcol (w ++ pad) = packNat Bcol w := by
    rw [packNat_append, packNat_replicate_zero, mul_zero, add_zero]
  have hlen : (w ++ pad).length = 2 ^ dCol := by
    rw [List.length_append, List.length_replicate]; omega
  have hlt : ∀ c ∈ w ++ pad, c < Bcol := by
    intro c hc
    rcases List.mem_append.mp hc with hcw | hcp
    · exact hw_lt c hcw
    · have hc0 : c = 0 := List.eq_of_mem_replicate hcp
      subst hc0; exact hB_pos
  rw [← hpack, treeUnpack_spec dCol (w ++ pad) [] hlen hlt, List.append_nil]

theorem getD_fastConv2DNatGuarded (dRow dCol Bcol : ℕ) (A B : List (List ℕ)) (k l : ℕ) :
    ((fastConv2DNatGuarded (fastPow2 dRow) (fastPow2 dCol) Bcol
        (mkTreePows dCol Bcol).2 (mkTreePows dRow (mkTreePows dCol Bcol).1).2 A B).getD k []).getD l 0 =
      ((polyMul2DNat A B).getD k []).getD l 0 := by
  dsimp only [fastConv2DNatGuarded]
  set bound := matSumNat A * matSumNat B
  by_cases hb0 : (bound == 0) = true
  · simp only [hb0, ↓reduceIte]
    have hbz : bound = 0 := beq_iff_eq.mp hb0
    have hle := getD_le_matSumNat (polyMul2DNat A B) k l
    rw [matSumNat_polyMul2DNat, show matSumNat A * matSumNat B = bound from rfl, hbz] at hle
    have hnil : (([] : List (List ℕ)).getD k []).getD l 0 = 0 := by cases k <;> cases l <;> rfl
    rw [hnil]; omega
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    set outRows := A.length + B.length
    set outCols := maxRowLenNat A + maxRowLenNat B
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, fastPow2_eq] at hcond
      rcases hcond with ⟨⟨hrows_le, hcols_le⟩, hbound_le⟩
      have hbound_lt : bound < Bcol := Nat.lt_of_succ_le hbound_le
      have hB_pos : 0 < Bcol := Nat.zero_lt_of_lt hbound_lt
      rw [mkTreePows_eq dCol Bcol]
      dsimp only
      rw [mkTreePows_eq dRow (Bcol ^ (2 ^ dCol))]
      simp only [forceNatBList_eq, forceNatB_eq, forceMatNat_eq, optBind_some]
      set Brow := Bcol ^ (2 ^ dCol)
      have hBrow_pos : 0 < Brow := pow_pos hB_pos _
      have hmapA : A.map (fun r => (treePack (specTreePows dCol Bcol) r).1) = A.map (packNat Bcol) := by
        refine List.map_congr_left fun r hr => ?_
        have hr_le : r.length ≤ 2 ^ dCol :=
          Nat.le_trans (row_len_le_maxRowLenNat hr) (Nat.le_trans (Nat.le_add_right _ _) hcols_le)
        rw [treePack_spec, List.take_of_length_le hr_le]
      have hmapB : B.map (fun r => (treePack (specTreePows dCol Bcol) r).1) = B.map (packNat Bcol) := by
        refine List.map_congr_left fun r hr => ?_
        have hr_le : r.length ≤ 2 ^ dCol :=
          Nat.le_trans (row_len_le_maxRowLenNat hr) (Nat.le_trans (Nat.le_add_left _ _) hcols_le)
        rw [treePack_spec, List.take_of_length_le hr_le]
      rw [hmapA, hmapB]
      have hlenA_le : (A.map (packNat Bcol)).length ≤ 2 ^ dRow := by
        rw [List.length_map]; exact Nat.le_trans (Nat.le_add_right _ _) hrows_le
      have hlenB_le : (B.map (packNat Bcol)).length ≤ 2 ^ dRow := by
        rw [List.length_map]; exact Nat.le_trans (Nat.le_add_left _ _) hrows_le
      rw [treePack_spec Brow dRow (A.map (packNat Bcol)),
        treePack_spec Brow dRow (B.map (packNat Bcol)),
        List.take_of_length_le hlenA_le, List.take_of_length_le hlenB_le,
        ← packNat_polyMulNat, ← map_packNat_polyMul2DNat]
      set W := polyMul2DNat A B
      have hW_rows : W.length ≤ outRows := length_polyMul2DNat_le A B
      have hW_rows_cap : W.length ≤ 2 ^ dRow := Nat.le_trans hW_rows hrows_le
      have hW_entry_lt : ∀ w ∈ W, ∀ c ∈ w, c < Bcol := by
        intro w hw c hc
        have hle : c ≤ matSumNat W := le_matSumNat_of_mem_mem hw hc
        rw [matSumNat_polyMul2DNat] at hle
        exact Nat.lt_of_le_of_lt hle hbound_lt
      have hW_row_pack_lt : ∀ z ∈ W.map (packNat Bcol), z < Brow := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        set wpad := w ++ List.replicate (2 ^ dCol - w.length) 0
        have hw_len : w.length ≤ 2 ^ dCol :=
          Nat.le_trans (row_len_polyMul2DNat_le A B hw) hcols_le
        have hwpad_pack : packNat Bcol wpad = packNat Bcol w := by
          dsimp [wpad]; rw [packNat_append, packNat_replicate_zero, mul_zero, add_zero]
        have hwpad_len : wpad.length = 2 ^ dCol := by
          dsimp [wpad]; rw [List.length_append, List.length_replicate]; omega
        have hwpad_lt : ∀ c ∈ wpad, c < Bcol := by
          intro c hc
          rcases List.mem_append.mp hc with hcw | hcp
          · exact hW_entry_lt w hw c hcw
          · have hc0 : c = 0 := List.eq_of_mem_replicate hcp
            subst hc0; exact hB_pos
        rw [← hwpad_pack]
        simpa [hwpad_len, Brow] using packNat_lt_pow wpad hwpad_lt
      have hRows_unpack :=
        unpack_row_eq (by rw [List.length_map]; exact hW_rows_cap) hW_row_pack_lt hBrow_pos
      rw [hRows_unpack]
      set Wpad := W ++ List.replicate (2 ^ dRow - W.length) ([] : List ℕ)
      have hWpad_map : W.map (packNat Bcol) ++ List.replicate (2 ^ dRow - (W.map (packNat Bcol)).length) 0 =
          Wpad.map (packNat Bcol) := by
        dsimp [Wpad]; rw [List.length_map, List.map_append, List.map_replicate]; rfl
      rw [hWpad_map, ← List.map_take, List.map_map]
      set Wt := Wpad.take outRows
      have hWt_mem : ∀ w ∈ Wt, w.length ≤ outCols ∧ ∀ c ∈ w, c < Bcol := by
        intro w hw
        have hw_pad : w ∈ Wpad := List.mem_of_mem_take hw
        rcases List.mem_append.mp hw_pad with hwW | hwRep
        · exact ⟨row_len_polyMul2DNat_le A B hwW, hW_entry_lt w hwW⟩
        · have hnil : w = [] := List.eq_of_mem_replicate hwRep
          subst hnil; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
      have hmap_simpl :
          Wt.map ((fun z => (treeUnpack (specTreePows dCol Bcol) z []).take outCols) ∘ packNat Bcol) =
            Wt.map (fun w => (w ++ List.replicate (2 ^ dCol - w.length) 0).take outCols) := by
        refine List.map_congr_left fun w hw => ?_
        rcases hWt_mem w hw with ⟨hw_out, hw_lt⟩
        dsimp only [Function.comp_apply]
        rw [unpack_row_eq (Nat.le_trans hw_out hcols_le) hw_lt hB_pos]
      rw [hmap_simpl]
      let rowFn : List ℕ → List ℕ := fun w => (w ++ List.replicate (2 ^ dCol - w.length) 0).take outCols
      have hrowFn_nil : (rowFn []).getD l 0 = 0 := by
        dsimp only [rowFn]
        rw [getD_take_append_pad_eq (w := []) (Nat.zero_le outCols) l]
        cases l <;> rfl
      rw [getD_map_mat rowFn hrowFn_nil Wt k]
      have hWt_eq : Wt.getD k [] = W.getD k [] := by
        dsimp [Wt, Wpad]
        rw [getD_take_mat]
        by_cases hko : k < outRows
        · simp only [hko, ↓reduceIte, getD_append_replicate_nil]
        · simp only [hko, ↓reduceIte]
          symm
          exact getD_of_ge_len_mat W k (by omega)
      rw [hWt_eq]
      exact getD_take_append_pad_eq (row_len_getD_le W (fun w hw => row_len_polyMul2DNat_le A B hw) k) l
    · rfl

/-! ## Section 3: Guarded Signed 2D Matrix Convolution and 1D Guarded `getD` Convolution -/

private lemma getD_splitPosNeg :
    ∀ (zs : List ℤ) (l : ℕ),
      ((splitPosNeg zs).1.getD l 0 : ℤ) - ((splitPosNeg zs).2.getD l 0 : ℤ) = zs.getD l 0
  | [], l => by cases l <;> rfl
  | .ofNat _ :: _, 0 => by simp [splitPosNeg]
  | .negSucc n :: _, 0 => by
      change (0 : ℤ) - ((n + 1 : ℕ) : ℤ) = Int.negSucc n
      omega
  | .ofNat _ :: zs, l + 1 => by simpa [splitPosNeg] using getD_splitPosNeg zs l
  | .negSucc _ :: zs, l + 1 => by simpa [splitPosNeg] using getD_splitPosNeg zs l

def splitPosNeg2D (M : List (List ℤ)) : List (List ℕ) × List (List ℕ) :=
  (M.map (fun r => (splitPosNeg r).1), M.map (fun r => (splitPosNeg r).2))

private lemma getD_splitPosNeg2D :
    ∀ (M : List (List ℤ)) (i j : ℕ),
      (((splitPosNeg2D M).1.getD i []).getD j 0 : ℤ) -
        (((splitPosNeg2D M).2.getD i []).getD j 0 : ℤ) = (M.getD i []).getD j 0
  | [], i, j => by cases i <;> cases j <;> rfl
  | r :: _, 0, j => getD_splitPosNeg r j
  | _ :: rs, i + 1, j => getD_splitPosNeg2D rs i j

def vecSubNatToZ : List ℕ → List ℕ → List ℤ
  | [], [] => []
  | [], y :: ys => -Int.ofNat y :: vecSubNatToZ [] ys
  | x :: xs, [] => Int.ofNat x :: xs.map Int.ofNat
  | x :: xs, y :: ys => (Int.ofNat x - Int.ofNat y) :: vecSubNatToZ xs ys

private lemma getD_map_ofNat :
    ∀ (u : List ℕ) (j : ℕ), (u.map Int.ofNat).getD j 0 = (u.getD j 0 : ℤ)
  | [], j => by cases j <;> rfl
  | _ :: _, 0 => rfl
  | _ :: xs, j + 1 => getD_map_ofNat xs j

private lemma getD_vecSubNatToZ :
    ∀ (u v : List ℕ) (j : ℕ), (vecSubNatToZ u v).getD j 0 = (u.getD j 0 : ℤ) - (v.getD j 0 : ℤ)
  | [], [], j => by cases j <;> rfl
  | [], _ :: _, 0 => by simp [vecSubNatToZ]
  | [], _ :: ys, j + 1 => by simpa [vecSubNatToZ] using getD_vecSubNatToZ [] ys j
  | _ :: _, [], 0 => by simp [vecSubNatToZ]
  | _ :: xs, [], j + 1 => by
      change (xs.map Int.ofNat).getD j 0 = (xs.getD j 0 : ℤ) - (([] : List ℕ).getD (j + 1) 0 : ℤ)
      rw [getD_map_ofNat]; simp
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, j + 1 => getD_vecSubNatToZ xs ys j

def matSubNatToZ : List (List ℕ) → List (List ℕ) → List (List ℤ)
  | [], [] => []
  | [], s :: ss => vecSubNatToZ [] s :: matSubNatToZ [] ss
  | r :: rs, [] => r.map Int.ofNat :: rs.map (List.map Int.ofNat)
  | r :: rs, s :: ss => vecSubNatToZ r s :: matSubNatToZ rs ss

private lemma getD_map_map_ofNat :
    ∀ (X : List (List ℕ)) (i j : ℕ),
      ((X.map (List.map Int.ofNat)).getD i []).getD j 0 = ((X.getD i []).getD j 0 : ℤ)
  | [], i, j => by cases i <;> cases j <;> rfl
  | r :: _, 0, j => getD_map_ofNat r j
  | _ :: rs, i + 1, j => getD_map_map_ofNat rs i j

private lemma getD_matSubNatToZ :
    ∀ (X Y : List (List ℕ)) (i j : ℕ),
      ((matSubNatToZ X Y).getD i []).getD j 0 =
        ((X.getD i []).getD j 0 : ℤ) - ((Y.getD i []).getD j 0 : ℤ)
  | [], [], i, j => by cases i <;> cases j <;> rfl
  | [], s :: _, 0, j => getD_vecSubNatToZ [] s j
  | [], _ :: ss, i + 1, j => by simpa [matSubNatToZ] using getD_matSubNatToZ [] ss i j
  | r :: _, [], 0, j => by
      change (r.map Int.ofNat).getD j 0 = (r.getD j 0 : ℤ) - (0 : ℤ)
      rw [getD_map_ofNat, sub_zero]
  | _ :: rs, [], i + 1, j => by
      change ((rs.map (List.map Int.ofNat)).getD i []).getD j 0 =
        ((rs.getD i []).getD j 0 : ℤ) - (0 : ℤ)
      rw [getD_map_map_ofNat, sub_zero]
  | r :: _, s :: _, 0, j => getD_vecSubNatToZ r s j
  | _ :: rs, _ :: ss, i + 1, j => getD_matSubNatToZ rs ss i j

def fastConv2DZGuarded (capRow capCol Bcol : ℕ) (colPows rowPows : List ℕ)
    (A B : List (List ℤ)) : List (List ℤ) :=
  let (Ap, An) := splitPosNeg2D A
  let (Bp, Bn) := splitPosNeg2D B
  let pp := fastConv2DNatGuarded capRow capCol Bcol colPows rowPows Ap Bp
  let nn := fastConv2DNatGuarded capRow capCol Bcol colPows rowPows An Bn
  let pn := fastConv2DNatGuarded capRow capCol Bcol colPows rowPows Ap Bn
  let np := fastConv2DNatGuarded capRow capCol Bcol colPows rowPows An Bp
  matSubNatToZ (matAddNat pp nn) (matAddNat pn np)

theorem getD_fastConv2DZGuarded (dRow dCol Bcol : ℕ) (A B : List (List ℤ)) (k l : ℕ) :
    ((fastConv2DZGuarded (fastPow2 dRow) (fastPow2 dCol) Bcol
        (mkTreePows dCol Bcol).2 (mkTreePows dRow (mkTreePows dCol Bcol).1).2 A B).getD k []).getD l 0 =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (l + 1),
          (A.getD i []).getD j 0 * (B.getD (k - i) []).getD (l - j) 0 := by
  dsimp only [fastConv2DZGuarded]
  rw [getD_matSubNatToZ, getD_matAddNat, getD_matAddNat,
    getD_fastConv2DNatGuarded, getD_fastConv2DNatGuarded,
    getD_fastConv2DNatGuarded, getD_fastConv2DNatGuarded,
    getD_polyMul2DNat, getD_polyMul2DNat, getD_polyMul2DNat, getD_polyMul2DNat]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← getD_splitPosNeg2D A i j, ← getD_splitPosNeg2D B (k - i) (l - j)]
  ring

def fastConv1DNatGuarded (cap B : ℕ) (pows : List ℕ) (u v : List ℕ) : List ℕ :=
  let bound := sListSumNat u * sListSumNat v
  if bound == 0 then
    []
  else
    let outLen := u.length + v.length
    if Nat.ble outLen cap && Nat.ble (bound + 1) B then
      optBind (forceNatB (treePack pows u).1) [] fun pU =>
      optBind (forceNatB (treePack pows v).1) [] fun pV =>
      optBind (forceNatB (pU * pV)) [] fun prod =>
      (treeUnpack pows prod []).take outLen
    else
      polyMulNat u v

theorem getD_fastConv1DNatGuarded (d B : ℕ) (u v : List ℕ) (k : ℕ) :
    (fastConv1DNatGuarded (fastPow2 d) B (mkTreePows d B).2 u v).getD k 0 =
      (polyMulNat u v).getD k 0 := by
  dsimp only [fastConv1DNatGuarded]
  set bound := sListSumNat u * sListSumNat v
  by_cases hb0 : (bound == 0) = true
  · simp only [hb0, ↓reduceIte]
    have hbz : bound = 0 := beq_iff_eq.mp hb0
    have hle := getD_le_sListSumNat (polyMulNat u v) k
    rw [sListSumNat_polyMulNat, show sListSumNat u * sListSumNat v = bound from rfl, hbz] at hle
    have hnil : ([] : List ℕ).getD k 0 = 0 := by cases k <;> rfl
    rw [hnil]; omega
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    set outLen := u.length + v.length
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, fastPow2_eq] at hcond
      rcases hcond with ⟨hlen_le, hbound_le⟩
      have hbound_lt : bound < B := Nat.lt_of_succ_le hbound_le
      have hB_pos : 0 < B := Nat.zero_lt_of_lt hbound_lt
      rw [mkTreePows_eq d B]
      simp only [forceNatB_eq, optBind_some]
      have hu_le : u.length ≤ 2 ^ d := Nat.le_trans (Nat.le_add_right _ _) hlen_le
      have hv_le : v.length ≤ 2 ^ d := Nat.le_trans (Nat.le_add_left _ _) hlen_le
      rw [treePack_spec, treePack_spec, List.take_of_length_le hu_le, List.take_of_length_le hv_le,
        ← packNat_polyMulNat]
      have hw_out : (polyMulNat u v).length ≤ outLen := row_len_polyMulNat_le u v
      have hw_lt : ∀ c ∈ polyMulNat u v, c < B := by
        intro c hc
        have hle : c ≤ sListSumNat (polyMulNat u v) := le_sListSumNat_of_mem hc
        rw [sListSumNat_polyMulNat] at hle
        exact Nat.lt_of_le_of_lt hle hbound_lt
      rw [unpack_row_eq (Nat.le_trans hw_out hlen_le) hw_lt hB_pos,
        getD_take_append_pad_eq hw_out]
    · rfl

end TruthMines.UnconditionalPrimeGaps
