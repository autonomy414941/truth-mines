import TruthMines.UnconditionalPrimeGaps.KroneckerPolyMul
import TruthMines.UnconditionalPrimeGaps.BitKronecker2D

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

/-! ## Section 4: Equivalence of Bit-Shifted Pre-Packed Windowed 2D Engine (`BitKronecker2D`) -/

@[simp] lemma bOptBind_some {α β : Type} (x : α) (d : β) (f : α → β) :
    bOptBind (some x) d f = f x := rfl

@[simp] lemma bForceNat_eq (n : ℕ) : bForceNat n = some n := by
  unfold bForceNat; simp [Nat.ble_eq]

@[simp] lemma bForceNatList_eq : ∀ (xs : List ℕ), bForceNatList xs = some xs
  | [] => rfl
  | x :: xs => by simp [bForceNatList, bForceNatList_eq xs]

@[simp] lemma bForceMatNat_eq : ∀ (M : List (List ℕ)), bForceMatNat M = some M
  | [] => rfl
  | r :: rs => by simp [bForceMatNat, bForceMatNat_eq rs]

@[simp] lemma bForceInt_eq (z : ℤ) : bForceInt z = some z := by
  cases z <;> simp [bForceInt]

@[simp] lemma bForceIntList_eq : ∀ (zs : List ℤ), bForceIntList zs = some zs
  | [] => rfl
  | z :: zs => by simp [bForceIntList, bForceIntList_eq zs]

@[simp] lemma bForceMatInt_eq : ∀ (M : List (List ℤ)), bForceMatInt M = some M
  | [] => rfl
  | r :: rs => by simp [bForceMatInt, bForceMatInt_eq rs]

lemma bRowSumNat_eq : ∀ (r : List ℕ), bRowSumNat r = sListSumNat r
  | [] => rfl
  | x :: xs => by simp [bRowSumNat, sListSumNat, Nat.add_eq, bRowSumNat_eq xs]

lemma bMatSumNat_eq : ∀ (M : List (List ℕ)), bMatSumNat M = matSumNat M
  | [] => rfl
  | r :: rs => by simp [bMatSumNat, matSumNat, Nat.add_eq, bRowSumNat_eq, bMatSumNat_eq rs]

lemma bMaxRowLen_eq : ∀ (M : List (List ℕ)), bMaxRowLen M = maxRowLenNat M
  | [] => rfl
  | r :: rs => by
      simp only [bMaxRowLen, maxRowLenNat, bMaxRowLen_eq rs]
      by_cases hle : maxRowLenNat rs ≤ r.length
      · have hb : Nat.ble (maxRowLenNat rs) r.length = true := Nat.ble_eq.mpr hle
        rw [hb]; simp [Nat.max_eq_left hle]
      · have hb : Nat.ble (maxRowLenNat rs) r.length = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        rw [hb]; simp [Nat.max_eq_right (Nat.le_of_not_le hle)]

lemma listDropNat_eq {α : Type} : ∀ (k : ℕ) (xs : List α), listDropNat k xs = xs.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => listDropNat_eq k xs

lemma listTakeNat_eq {α : Type} : ∀ (k : ℕ) (xs : List α), listTakeNat k xs = xs.take k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (x :: ·) (listTakeNat_eq k xs)

private lemma nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private lemma nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

lemma bitPack_eq_treePack (b : ℕ) :
    ∀ (d : ℕ) (xs : List ℕ),
      bitPack (mkShifts d b) xs = treePack (specTreePows d (2 ^ b)) xs
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | d + 1, x :: xs => by
      simp only [mkShifts, bitPack, specTreePows, treePack, bitPack_eq_treePack b d]
      rcases treePack (specTreePows d (2 ^ b)) (x :: xs) with ⟨lo, _ | ⟨y, ys⟩⟩
      · rfl
      · rcases treePack (specTreePows d (2 ^ b)) (y :: ys) with ⟨hi, xs2⟩
        simp only [forceNatB_eq, optBind_some, Prod.mk.injEq]
        refine ⟨?_, trivial⟩
        rw [Nat.add_eq, nat_shiftLeft_eq, nat_shiftLeft_eq, pow_mul, mul_comm]

lemma bitUnpack_eq_treeUnpack (b : ℕ) :
    ∀ (d : ℕ) (n : ℕ) (acc : List ℕ),
      bitUnpack (mkShifts d b) n acc = treeUnpack (specTreePows d (2 ^ b)) n acc
  | 0, _, _ => rfl
  | d + 1, n, acc => by
      simp only [mkShifts, bitUnpack, specTreePows, treeUnpack,
        forceNatB_eq, optBind_some]
      have hs : (2 ^ b) ^ (2 ^ d) = 2 ^ (Nat.shiftLeft b d) := by
        rw [nat_shiftLeft_eq, pow_mul]
      have hdiv : Nat.shiftRight n (Nat.shiftLeft b d) = n / ((2 ^ b) ^ (2 ^ d)) := by
        rw [nat_shiftRight_eq, hs]
      have hmod :
          Nat.sub n (Nat.shiftLeft (n / ((2 ^ b) ^ (2 ^ d))) (Nat.shiftLeft b d)) =
            n % ((2 ^ b) ^ (2 ^ d)) := by
        rw [Nat.sub_eq, nat_shiftLeft_eq (n / _), ← hs, mul_comm]
        exact (Nat.mod_def n _).symm
      rw [hdiv, hmod, bitUnpack_eq_treeUnpack b d, bitUnpack_eq_treeUnpack b d]

private lemma bSpan_mkShifts (b : ℕ) : ∀ (d : ℕ), bSpan (mkShifts d b) = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      simp only [mkShifts, bSpan, nat_shiftLeft_eq, bSpan_mkShifts b d, pow_succ]
      ring

private lemma length_bitUnpack_mkShifts (b : ℕ) :
    ∀ (d : ℕ) (n : ℕ) (acc : List ℕ),
      (bitUnpack (mkShifts d b) n acc).length = 2 ^ d + acc.length
  | 0, _, _ => by simp [mkShifts, bitUnpack]; omega
  | d + 1, n, acc => by
      simp only [mkShifts, bitUnpack, length_bitUnpack_mkShifts b d]
      rw [pow_succ]; omega

private lemma bitUnpack_append_acc (b : ℕ) :
    ∀ (d : ℕ) (n : ℕ) (acc : List ℕ),
      bitUnpack (mkShifts d b) n acc = bitUnpack (mkShifts d b) n [] ++ acc
  | 0, _, _ => rfl
  | d + 1, n, acc => by
      simp only [mkShifts, bitUnpack]
      rw [bitUnpack_append_acc b d _ (bitUnpack _ _ acc),
        bitUnpack_append_acc b d _ acc,
        bitUnpack_append_acc b d _ (bitUnpack _ _ []),
        List.append_assoc]

private def filterIdxNat (loIdx hiIdx : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | idx, x :: xs =>
      if loIdx ≤ idx ∧ idx < hiIdx then
        x :: filterIdxNat loIdx hiIdx (idx + 1) xs
      else
        filterIdxNat loIdx hiIdx (idx + 1) xs

private lemma filterIdxNat_append (lo hi : ℕ) :
    ∀ (A B : List ℕ) (idx : ℕ),
      filterIdxNat lo hi idx (A ++ B) =
        filterIdxNat lo hi idx A ++ filterIdxNat lo hi (idx + A.length) B
  | [], _, idx => by simp [filterIdxNat]
  | x :: xs, B, idx => by
      simp only [List.cons_append, filterIdxNat, List.length_cons]
      have hidx : idx + (xs.length + 1) = (idx + 1) + xs.length := by omega
      rw [hidx, filterIdxNat_append lo hi xs B (idx + 1)]
      split_ifs <;> simp

private lemma filterIdxNat_empty {lo hi : ℕ} :
    ∀ (L : List ℕ) (idx : ℕ), (hi ≤ idx ∨ idx + L.length ≤ lo) → filterIdxNat lo hi idx L = []
  | [], _, _ => rfl
  | _ :: xs, idx, h => by
      have hn : ¬(lo ≤ idx ∧ idx < hi) := by
        simp only [List.length_cons] at h; omega
      simp only [filterIdxNat, hn, ↓reduceIte]
      refine filterIdxNat_empty xs (idx + 1) ?_
      simp only [List.length_cons] at h; omega

private lemma filterIdxNat_shift (lo hi : ℕ) :
    ∀ (L : List ℕ) (idx : ℕ),
      filterIdxNat (lo + 1) (hi + 1) (idx + 1) L = filterIdxNat lo hi idx L
  | [], _ => rfl
  | x :: xs, idx => by
      have hiff : (lo + 1 ≤ idx + 1 ∧ idx + 1 < hi + 1) ↔ (lo ≤ idx ∧ idx < hi) := by omega
      simp only [filterIdxNat, hiff, filterIdxNat_shift lo hi xs (idx + 1)]

private lemma filterIdxNat_zero_pos (hi : ℕ) :
    ∀ (L : List ℕ) (idx : ℕ), 1 ≤ idx → filterIdxNat 0 hi idx L = filterIdxNat 1 hi idx L
  | [], _, _ => rfl
  | x :: xs, idx, h1 => by
      have hiff : (0 ≤ idx ∧ idx < hi) ↔ (1 ≤ idx ∧ idx < hi) := by omega
      simp only [filterIdxNat, hiff, filterIdxNat_zero_pos hi xs (idx + 1) (by omega)]

private lemma filterIdxNat_zero_eq_drop_take :
    ∀ (L : List ℕ) (lo keep : ℕ),
      filterIdxNat lo (lo + keep) 0 L = (L.drop lo).take keep
  | [], _, _ => by simp [filterIdxNat]
  | x :: xs, 0, 0 => filterIdxNat_empty (x :: xs) 0 (Or.inl (Nat.le_refl 0))
  | x :: xs, 0, k + 1 => by
      dsimp only [filterIdxNat]
      have h0 : 0 ≤ 0 ∧ 0 < 0 + (k + 1) := by omega
      rw [ite_eq_left h0, zero_add, zero_add, List.drop_zero, List.take_succ_cons,
        filterIdxNat_zero_pos (k + 1) xs 1 (Nat.le_refl 1),
        show k + 1 = 0 + k + 1 by omega,
        filterIdxNat_shift 0 (0 + k) xs 0,
        filterIdxNat_zero_eq_drop_take xs 0 k, List.drop_zero]
  | _ :: xs, l + 1, keep => by
      have hn : ¬(l + 1 ≤ 0 ∧ 0 < l + 1 + keep) := by omega
      simp only [filterIdxNat, hn, ↓reduceIte, zero_add, List.drop_succ_cons]
      have hrew : l + 1 + keep = (l + keep) + 1 := by omega
      rw [hrew, filterIdxNat_shift l (l + keep) xs 0,
        filterIdxNat_zero_eq_drop_take xs l keep]

private lemma bitUnpackWin_eq_filterIdxNat (b lo hi : ℕ) :
    ∀ (d base n : ℕ) (acc : List ℕ),
      bitUnpackWin (mkShifts d b) base (2 ^ d) lo hi n acc =
        filterIdxNat lo hi base (bitUnpack (mkShifts d b) n []) ++ acc
  | 0, base, n, acc => by
      simp only [mkShifts, bitUnpackWin, bitUnpack, filterIdxNat]
      by_cases h : lo ≤ base ∧ base < hi
      · have hb : (Nat.ble lo base && Nat.blt base hi) = true := by
          simp [Nat.ble_eq, Nat.blt_eq, h.1, h.2]
        simp [h, hb]
      · have hb : (Nat.ble lo base && Nat.blt base hi) = false := by
          by_contra hc
          simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
          exact h hc
        simp [h, hb]
  | d + 1, base, n, acc => by
      set s := Nat.shiftLeft b d
      set hiN := Nat.shiftRight n s
      set loN := Nat.sub n (Nat.shiftLeft hiN s)
      set Llo := bitUnpack (mkShifts d b) loN []
      set Lhi := bitUnpack (mkShifts d b) hiN []
      have hlen_lo : Llo.length = 2 ^ d := by
        simpa using length_bitUnpack_mkShifts b d loN []
      have hlen_hi : Lhi.length = 2 ^ d := by
        simpa using length_bitUnpack_mkShifts b d hiN []
      have hunp : bitUnpack (mkShifts (d + 1) b) n [] = Llo ++ Lhi := by
        change bitUnpack (mkShifts d b) loN (bitUnpack (mkShifts d b) hiN []) = Llo ++ Lhi
        exact bitUnpack_append_acc b d loN Lhi
      have hhalf : Nat.shiftRight (2 ^ (d + 1)) 1 = 2 ^ d := by
        rw [nat_shiftRight_eq, pow_one, pow_succ, Nat.mul_div_cancel _ (by decide)]
      rw [hunp]
      dsimp only [mkShifts, bitUnpackWin]
      by_cases hout : (Nat.ble hi base || Nat.ble (Nat.add base (2 ^ (d + 1))) lo) = true
      · simp only [hout, ↓reduceIte]
        have hcond : hi ≤ base ∨ base + (Llo ++ Lhi).length ≤ lo := by
          simp only [Bool.or_eq_true, Nat.ble_eq, Nat.add_eq] at hout
          rw [List.length_append, hlen_lo, hlen_hi, pow_succ] at *
          omega
        rw [filterIdxNat_empty _ _ hcond, List.nil_append]
      · simp only [hout, Bool.false_eq_true, ↓reduceIte]
        rw [hhalf, Nat.add_eq, filterIdxNat_append, hlen_lo, List.append_assoc]
        set mid := base + 2 ^ d
        set accHi := if Nat.blt mid hi then bitUnpackWin (mkShifts d b) mid (2 ^ d) lo hi hiN acc else acc
        have haccHi : accHi = filterIdxNat lo hi mid Lhi ++ acc := by
          dsimp only [accHi]
          by_cases h1 : Nat.blt mid hi = true
          · simp only [h1, ↓reduceIte]
            exact bitUnpackWin_eq_filterIdxNat b lo hi d mid hiN acc
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            have hge : hi ≤ mid := by
              by_contra hlt; exact h1 (Nat.blt_eq.mpr (Nat.lt_of_not_le hlt))
            rw [filterIdxNat_empty Lhi mid (Or.inl hge), List.nil_append]
        by_cases h2 : Nat.blt lo mid = true
        · simp only [h2, ↓reduceIte]
          exact (bitUnpackWin_eq_filterIdxNat b lo hi d base loN accHi).trans
            (by rw [haccHi])
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hge : base + Llo.length ≤ lo := by
            rw [hlen_lo]
            by_contra hlt; exact h2 (Nat.blt_eq.mpr (Nat.lt_of_not_le hlt))
          rw [haccHi, filterIdxNat_empty Llo base (Or.inr hge), List.nil_append]

private lemma bitUnpackWin_zero_eq_drop_take (b d lo keep n : ℕ) :
    bitUnpackWin (mkShifts d b) 0 (bSpan (mkShifts d b)) lo (lo + keep) n [] =
      ((bitUnpack (mkShifts d b) n []).drop lo).take keep := by
  rw [bSpan_mkShifts, bitUnpackWin_eq_filterIdxNat, List.append_nil,
    filterIdxNat_zero_eq_drop_take]

private lemma packRowsBit_eq (dCol bBits : ℕ) :
    ∀ (M : List (List ℕ)),
      (∀ r ∈ M, r.length ≤ 2 ^ dCol) →
        packRowsBit (mkShifts dCol bBits) M = M.map (packNat (2 ^ bBits))
  | [], _ => rfl
  | r :: rs, hM => by
      simp only [packRowsBit, List.map_cons,
        bitPack_eq_treePack, treePack_spec,
        List.take_of_length_le (hM r List.mem_cons_self),
        packRowsBit_eq dCol bBits rs (fun a ha => hM a (List.mem_cons_of_mem _ ha))]

private lemma packNat_eq_zero_of_sum_zero (B : ℕ) :
    ∀ (r : List ℕ), sListSumNat r = 0 → packNat B r = 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [sListSumNat] at h
      have hx : x = 0 := by omega
      have hxs : sListSumNat xs = 0 := by omega
      simp [packNat, hx, packNat_eq_zero_of_sum_zero B xs hxs]

private lemma packMat_eq_zero_of_matSum_zero (Bcol Brow : ℕ) :
    ∀ (M : List (List ℕ)), matSumNat M = 0 → packNat Brow (M.map (packNat Bcol)) = 0
  | [], _ => rfl
  | r :: rs, h => by
      simp only [matSumNat] at h
      have hr : sListSumNat r = 0 := by omega
      have hrs : matSumNat rs = 0 := by omega
      simp [packNat, packNat_eq_zero_of_sum_zero Bcol r hr,
        packMat_eq_zero_of_matSum_zero Bcol Brow rs hrs]

def IsPackedMat2D (capRow capCol dCol bBits : ℕ) (M : List (List ℕ)) (ps : ℕ × ℕ) : Prop :=
  ps.1 = packNat ((2 ^ bBits) ^ (2 ^ dCol)) (M.map (packNat (2 ^ bBits))) ∧
  ps.2 = matSumNat M ∧
  M.length ≤ capRow ∧
  maxRowLenNat M ≤ capCol

theorem packMat2DChecked_spec {capRow capCol dRow dCol bBits : ℕ}
    (hRow : capRow ≤ 2 ^ dRow) (hCol : capCol ≤ 2 ^ dCol)
    {M : List (List ℕ)} {ps : ℕ × ℕ}
    (h : packMat2DChecked capRow capCol
      (mkShifts dCol bBits) (mkShifts dRow (bBits * 2 ^ dCol)) M = some ps) :
    IsPackedMat2D capRow capCol dCol bBits M ps := by
  unfold packMat2DChecked at h
  rw [bMatSumNat_eq, bMaxRowLen_eq] at h
  by_cases hcap : (Nat.ble M.length capRow && Nat.ble (maxRowLenNat M) capCol) = true
  · rw [hcap] at h; dsimp only [↓reduceIte] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcap
    rcases hcap with ⟨hM_row, hM_col⟩
    by_cases hs0 : (matSumNat M == 0) = true
    · rw [hs0] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      have hsz : matSumNat M = 0 := beq_iff_eq.mp hs0
      exact ⟨(packMat_eq_zero_of_matSum_zero _ _ M hsz).symm, hsz.symm, hM_row, hM_col⟩
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨?_, rfl, hM_row, hM_col⟩
      unfold packMatBit
      rw [packRowsBit_eq dCol bBits M
          (fun r hr => Nat.le_trans (row_len_le_maxRowLenNat hr) (Nat.le_trans hM_col hCol)),
        bitPack_eq_treePack, treePack_spec]
      have hlen_le : (M.map (packNat (2 ^ bBits))).length ≤ 2 ^ dRow := by
        rw [List.length_map]; exact Nat.le_trans hM_row hRow
      rw [List.take_of_length_le hlen_le, pow_mul]
  · simp [hcap] at h

def sumPolyMul2DNat : List (List (List ℕ) × List (List ℕ)) → List (List ℕ)
  | [] => []
  | (A, B) :: rest => matAddNat (polyMul2DNat A B) (sumPolyMul2DNat rest)

lemma getD_sumPolyMul2DNat :
    ∀ (mps : List (List (List ℕ) × List (List ℕ))) (k l : ℕ),
      ((sumPolyMul2DNat mps).getD k []).getD l 0 =
        (mps.map (fun p => ((polyMul2DNat p.1 p.2).getD k []).getD l 0)).sum
  | [], k, l => by cases k <;> cases l <;> rfl
  | (A, B) :: rest, k, l => by
      simp only [sumPolyMul2DNat, getD_matAddNat, List.map_cons, List.sum_cons,
        getD_sumPolyMul2DNat rest k l]

private lemma dotPackedPairs_spec {capA capB capC capD dRow dCol bBits : ℕ}
    (hRow : capA + capC ≤ 2 ^ dRow) (hCol : capB + capD ≤ 2 ^ dCol) :
    ∀ (mps : List (List (List ℕ) × List (List ℕ)))
      (pps : List ((ℕ × ℕ) × (ℕ × ℕ)))
      (accP accS : ℕ),
      List.Forall₂ (fun mp pp =>
        IsPackedMat2D capA capB dCol bBits mp.1 pp.1 ∧
        IsPackedMat2D capC capD dCol bBits mp.2 pp.2) mps pps →
      let W := sumPolyMul2DNat mps
      let Brow := (2 ^ bBits) ^ (2 ^ dCol)
      dotPackedPairs pps accP accS =
        (accP + packNat Brow (W.map (packNat (2 ^ bBits))), accS + matSumNat W) ∧
      W.length ≤ 2 ^ dRow ∧
      (∀ w ∈ W, w.length ≤ 2 ^ dCol)
  | [], [], accP, accS, _ => by
      simp [sumPolyMul2DNat, dotPackedPairs, packNat, matSumNat]
  | (A, B) :: mps, (pa, pb) :: pps, accP, accS, hrel => by
      cases hrel with
      | cons hp hrest =>
          rcases hp with ⟨⟨hpa1, hpa2, hA_row, hA_col⟩, ⟨hpb1, hpb2, hB_row, hB_col⟩⟩
          rcases pa with ⟨pA, sA⟩
          rcases pb with ⟨pB, sB⟩
          dsimp only at hpa1 hpa2 hpb1 hpb2
          set Bcol := 2 ^ bBits
          set Brow := Bcol ^ (2 ^ dCol)
          set Wrest := sumPolyMul2DNat mps
          set Wab := polyMul2DNat A B
          have hWab_row : Wab.length ≤ 2 ^ dRow :=
            Nat.le_trans (length_polyMul2DNat_le A B) (Nat.le_trans (Nat.add_le_add hA_row hB_row) hRow)
          have hWab_col : ∀ w ∈ Wab, w.length ≤ 2 ^ dCol := fun w hw =>
            Nat.le_trans (row_len_polyMul2DNat_le A B hw) (Nat.le_trans (Nat.add_le_add hA_col hB_col) hCol)
          have hpack_ab : pA * pB = packNat Brow (Wab.map (packNat Bcol)) := by
            rw [hpa1, hpb1, ← packNat_polyMulNat, ← map_packNat_polyMul2DNat]
          have hsum_ab : sA * sB = matSumNat Wab := by
            rw [hpa2, hpb2, ← matSumNat_polyMul2DNat]
          have hpack_tot :
              packNat Brow ((matAddNat Wab Wrest).map (packNat Bcol)) =
                packNat Brow (Wab.map (packNat Bcol)) + packNat Brow (Wrest.map (packNat Bcol)) := by
            rw [map_packNat_matAddNat, packNat_vecAddNat]
          by_cases hzero : (sA == 0 || sB == 0) = true
          · have hsab0 : sA * sB = 0 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hzero
              rcases hzero with rfl | rfl <;> simp
            have hWab_s0 : matSumNat Wab = 0 := by rw [← hsum_ab]; exact hsab0
            have hWab_p0 : packNat Brow (Wab.map (packNat Bcol)) = 0 :=
              packMat_eq_zero_of_matSum_zero Bcol Brow Wab hWab_s0
            rcases dotPackedPairs_spec hRow hCol mps pps accP accS hrest with ⟨hd, hWr_row, hWr_col⟩
            refine ⟨?_, ?_, ?_⟩
            · simp only [dotPackedPairs, hzero, ↓reduceIte, sumPolyMul2DNat]
              rw [hd, hpack_tot, matSumNat_matAddNat, hWab_p0, hWab_s0, zero_add, zero_add]
            · simp only [sumPolyMul2DNat, length_matAddNat]; exact max_le hWab_row hWr_row
            · intro w hw; exact row_len_matAddNat_le hWab_col hWr_col w hw
          · rcases dotPackedPairs_spec hRow hCol mps pps (accP + pA * pB) (accS + sA * sB) hrest with
              ⟨hd, hWr_row, hWr_col⟩
            refine ⟨?_, ?_, ?_⟩
            · simp only [dotPackedPairs, hzero, Bool.false_eq_true, ↓reduceIte,
                Nat.add_eq, Nat.mul_eq, sumPolyMul2DNat]
              rw [hd, hpack_tot, matSumNat_matAddNat, hpack_ab, hsum_ab, add_assoc, add_assoc]
            · simp only [sumPolyMul2DNat, length_matAddNat]; exact max_le hWab_row hWr_row
            · intro w hw; exact row_len_matAddNat_le hWab_col hWr_col w hw

private lemma getD_drop_nat :
    ∀ (w : List ℕ) (lo j : ℕ), (w.drop lo).getD j 0 = w.getD (lo + j) 0
  | [], lo, j => by
      rw [List.drop_nil]
      cases j <;> cases lo + _ <;> rfl
  | _ :: _, 0, j => by simp
  | _ :: xs, lo + 1, j => by
      have h : lo + 1 + j = (lo + j) + 1 := by omega
      rw [List.drop_succ_cons, getD_drop_nat xs lo j, h]; rfl

private lemma getD_drop_mat :
    ∀ (W : List (List ℕ)) (lo i : ℕ), (W.drop lo).getD i [] = W.getD (lo + i) []
  | [], lo, i => by
      rw [List.drop_nil]
      cases i <;> cases lo + _ <;> rfl
  | _ :: _, 0, i => by simp
  | _ :: ws, lo + 1, i => by
      have h : lo + 1 + i = (lo + i) + 1 := by omega
      rw [List.drop_succ_cons, getD_drop_mat ws lo i, h]; rfl

private lemma unpackRowsBit_eq (bBits dCol cLo cKeep : ℕ) :
    ∀ (zs : List ℕ),
      unpackRowsBit (mkShifts dCol bBits) (bSpan (mkShifts dCol bBits)) cLo (cLo + cKeep) zs =
        zs.map (fun z => ((bitUnpack (mkShifts dCol bBits) z []).drop cLo).take cKeep)
  | [] => rfl
  | z :: zs => by
      simp [unpackRowsBit, bitUnpackWin_zero_eq_drop_take,
        unpackRowsBit_eq bBits dCol cLo cKeep zs]

theorem evalDot2DNatWin_spec {capA capB capC capD dRow dCol bBits rLo rKeep cLo cKeep : ℕ}
    (hRow : capA + capC ≤ 2 ^ dRow) (hCol : capB + capD ≤ 2 ^ dCol)
    {mps : List (List (List ℕ) × List (List ℕ))}
    {pps : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hrel : List.Forall₂ (fun mp pp =>
      IsPackedMat2D capA capB dCol bBits mp.1 pp.1 ∧
      IsPackedMat2D capC capD dCol bBits mp.2 pp.2) mps pps)
    {out : List (List ℕ)}
    (heval : evalDot2DNatWin bBits (mkShifts dCol bBits) (mkShifts dRow (bBits * 2 ^ dCol))
      rLo rKeep cLo cKeep pps = some out)
    {i j : ℕ} (hi : i < rKeep) (hj : j < cKeep) :
    (out.getD i []).getD j 0 =
      (mps.map (fun p => ((polyMul2DNat p.1 p.2).getD (rLo + i) []).getD (cLo + j) 0)).sum := by
  rw [← getD_sumPolyMul2DNat]
  rcases dotPackedPairs_spec hRow hCol mps pps 0 0 hrel with ⟨hdot, hW_row, hW_col⟩
  simp only [zero_add] at hdot
  unfold evalDot2DNatWin at heval
  rw [hdot] at heval
  set W := sumPolyMul2DNat mps
  set Bcol := 2 ^ bBits
  set Brow := Bcol ^ (2 ^ dCol)
  have hBcol_pos : 0 < Bcol := pow_pos (by decide) _
  have hBrow_pos : 0 < Brow := pow_pos hBcol_pos _
  by_cases hble : Nat.ble (Nat.add (matSumNat W) 1) (Nat.shiftLeft 1 bBits) = true
  · simp only [hble, ↓reduceIte] at heval
    have hbound_lt : matSumNat W < Bcol := by
      rw [Nat.ble_eq, Nat.add_eq, nat_shiftLeft_eq, one_mul] at hble
      exact Nat.lt_of_succ_le hble
    by_cases hb0 : (matSumNat W == 0) = true
    · simp only [hb0, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      have hbz : matSumNat W = 0 := beq_iff_eq.mp hb0
      have hle := getD_le_matSumNat W (rLo + i) (cLo + j)
      rw [hbz] at hle
      have hnil : (([] : List (List ℕ)).getD i []).getD j 0 = 0 := by cases i <;> cases j <;> rfl
      rw [hnil]; omega
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      unfold unpackMatBitWin
      have hBrow_eq : 2 ^ (bBits * 2 ^ dCol) = Brow := by
        dsimp [Brow, Bcol]; rw [pow_mul]
      simp only [Nat.add_eq]
      rw [unpackRowsBit_eq, bitUnpackWin_zero_eq_drop_take,
        bitUnpack_eq_treeUnpack (bBits * 2 ^ dCol) dRow, hBrow_eq]
      have hW_entry_lt : ∀ w ∈ W, ∀ c ∈ w, c < Bcol := fun w hw c hc =>
        Nat.lt_of_le_of_lt (le_matSumNat_of_mem_mem hw hc) hbound_lt
      have hW_row_pack_lt : ∀ z ∈ W.map (packNat Bcol), z < Brow := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        set wpad := w ++ List.replicate (2 ^ dCol - w.length) 0
        have hw_len : w.length ≤ 2 ^ dCol := hW_col w hw
        have hwpad_pack : packNat Bcol wpad = packNat Bcol w := by
          dsimp [wpad]; rw [packNat_append, packNat_replicate_zero, mul_zero, add_zero]
        have hwpad_len : wpad.length = 2 ^ dCol := by
          dsimp [wpad]; rw [List.length_append, List.length_replicate]; omega
        have hwpad_lt : ∀ c ∈ wpad, c < Bcol := by
          intro c hc
          rcases List.mem_append.mp hc with hcw | hcp
          · exact hW_entry_lt w hw c hcw
          · have hc0 : c = 0 := List.eq_of_mem_replicate hcp; subst hc0; exact hBcol_pos
        rw [← hwpad_pack]
        simpa [hwpad_len, Brow] using packNat_lt_pow wpad hwpad_lt
      rw [unpack_row_eq (by rw [List.length_map]; exact hW_row) hW_row_pack_lt hBrow_pos]
      set Wpad := W ++ List.replicate (2 ^ dRow - W.length) ([] : List ℕ)
      have hWpad_map :
          W.map (packNat Bcol) ++ List.replicate (2 ^ dRow - (W.map (packNat Bcol)).length) 0 =
            Wpad.map (packNat Bcol) := by
        dsimp [Wpad]; rw [List.length_map, List.map_append, List.map_replicate]; rfl
      rw [hWpad_map, ← List.map_drop, ← List.map_take, List.map_map]
      set Wwin := (Wpad.drop rLo).take rKeep
      have hWwin_mem : ∀ w ∈ Wwin, w.length ≤ 2 ^ dCol ∧ ∀ c ∈ w, c < Bcol := by
        intro w hw
        have hw_pad : w ∈ Wpad := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        rcases List.mem_append.mp hw_pad with hwW | hwRep
        · exact ⟨hW_col w hwW, hW_entry_lt w hwW⟩
        · have hnil : w = [] := List.eq_of_mem_replicate hwRep
          subst hnil; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
      let rowFn : List ℕ → List ℕ := fun w =>
        ((w ++ List.replicate (2 ^ dCol - w.length) 0).drop cLo).take cKeep
      have hmap_simpl :
          Wwin.map ((fun z => ((bitUnpack (mkShifts dCol bBits) z []).drop cLo).take cKeep) ∘
              packNat Bcol) =
            Wwin.map rowFn := by
        refine List.map_congr_left fun w hw => ?_
        rcases hWwin_mem w hw with ⟨hw_len, hw_lt⟩
        dsimp only [Function.comp_apply, rowFn]
        rw [bitUnpack_eq_treeUnpack, unpack_row_eq hw_len hw_lt hBcol_pos]
      rw [hmap_simpl]
      have hrowFn_nil : (rowFn []).getD j 0 = 0 := by
        dsimp only [rowFn]
        rw [List.nil_append, getD_take_nat]
        simp only [hj, ↓reduceIte, getD_drop_nat, getD_replicate_nat_zero]
      rw [getD_map_mat rowFn hrowFn_nil Wwin i]
      have hWwin_i : Wwin.getD i [] = W.getD (rLo + i) [] := by
        dsimp only [Wwin, Wpad]
        rw [getD_take_mat]
        simp only [hi, ↓reduceIte, getD_drop_mat, getD_append_replicate_nil]
      rw [hWwin_i]
      dsimp only [rowFn]
      rw [getD_take_nat]
      simp only [hj, ↓reduceIte, getD_drop_nat, getD_append_replicate_zero]
  · simp only [hble, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

private lemma bSplitPosNeg1D_eq : ∀ (zs : List ℤ), bSplitPosNeg1D zs = splitPosNeg zs
  | [] => rfl
  | .ofNat _ :: zs => by simp [bSplitPosNeg1D, splitPosNeg, bSplitPosNeg1D_eq zs]
  | .negSucc _ :: zs => by simp [bSplitPosNeg1D, splitPosNeg, Nat.add_eq, bSplitPosNeg1D_eq zs]

private lemma bSplitPosNeg2D_eq : ∀ (M : List (List ℤ)), bSplitPosNeg2D M = splitPosNeg2D M
  | [] => rfl
  | r :: rs => by
      rcases h1 : bSplitPosNeg2D rs with ⟨mp, mn⟩
      have ih := bSplitPosNeg2D_eq rs
      rw [h1] at ih
      unfold splitPosNeg2D at ih ⊢
      injection ih with ihp ihn
      simp [bSplitPosNeg2D, h1, bSplitPosNeg1D_eq, ihp, ihn]

private lemma getD_bVecSubNatToZ :
    ∀ (u v : List ℕ) (j : ℕ),
      (bVecSubNatToZ u v).getD j 0 = (u.getD j 0 : ℤ) - (v.getD j 0 : ℤ)
  | [], [], j => by cases j <;> simp [bVecSubNatToZ]
  | [], _ :: _, 0 => by simp [bVecSubNatToZ, Int.negOfNat_eq]
  | [], _ :: ys, j + 1 => by simpa [bVecSubNatToZ] using getD_bVecSubNatToZ [] ys j
  | _ :: _, [], 0 => by simp [bVecSubNatToZ]
  | _ :: xs, [], j + 1 => by simpa [bVecSubNatToZ] using getD_bVecSubNatToZ xs [] j
  | _ :: _, _ :: _, 0 => by simp [bVecSubNatToZ, Int.subNatNat_eq_coe]
  | _ :: xs, _ :: ys, j + 1 => by simpa [bVecSubNatToZ] using getD_bVecSubNatToZ xs ys j

private lemma getD_bMatSubNatToZ :
    ∀ (X Y : List (List ℕ)) (i j : ℕ),
      ((bMatSubNatToZ X Y).getD i []).getD j 0 =
        ((X.getD i []).getD j 0 : ℤ) - ((Y.getD i []).getD j 0 : ℤ)
  | [], [], i, j => by cases i <;> cases j <;> simp [bMatSubNatToZ]
  | [], s :: _, 0, j => by simpa [bMatSubNatToZ] using getD_bVecSubNatToZ [] s j
  | [], _ :: ss, i + 1, j => by simpa [bMatSubNatToZ] using getD_bMatSubNatToZ [] ss i j
  | r :: _, [], 0, j => by simpa [bMatSubNatToZ] using getD_bVecSubNatToZ r [] j
  | _ :: rs, [], i + 1, j => by simpa [bMatSubNatToZ] using getD_bMatSubNatToZ rs [] i j
  | r :: _, s :: _, 0, j => by simpa [bMatSubNatToZ] using getD_bVecSubNatToZ r s j
  | _ :: rs, _ :: ss, i + 1, j => by simpa [bMatSubNatToZ] using getD_bMatSubNatToZ rs ss i j

def IsPackedSignedMat2D (capRow capCol dCol bBits : ℕ) (M : List (List ℤ))
    (ps : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  IsPackedMat2D capRow capCol dCol bBits (splitPosNeg2D M).1 ps.1 ∧
  IsPackedMat2D capRow capCol dCol bBits (splitPosNeg2D M).2 ps.2

theorem packSignedMat2DChecked_spec {capRow capCol dRow dCol bBits : ℕ}
    (hRow : capRow ≤ 2 ^ dRow) (hCol : capCol ≤ 2 ^ dCol)
    {M : List (List ℤ)} {ps : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : packSignedMat2DChecked capRow capCol
      (mkShifts dCol bBits) (mkShifts dRow (bBits * 2 ^ dCol)) M = some ps) :
    IsPackedSignedMat2D capRow capCol dCol bBits M ps := by
  unfold packSignedMat2DChecked at h
  rw [bSplitPosNeg2D_eq] at h
  cases hp : packMat2DChecked capRow capCol (mkShifts dCol bBits)
      (mkShifts dRow (bBits * 2 ^ dCol)) (splitPosNeg2D M).1 with
  | none => simp [hp] at h
  | some pp =>
      cases hn : packMat2DChecked capRow capCol (mkShifts dCol bBits)
          (mkShifts dRow (bBits * 2 ^ dCol)) (splitPosNeg2D M).2 with
      | none => simp [hp, hn] at h
      | some pn =>
          simp only [hp, hn, Option.some.injEq] at h
          subst h
          exact ⟨packMat2DChecked_spec hRow hCol hp, packMat2DChecked_spec hRow hCol hn⟩

def splitSignedMatPairs :
    List (List (List ℤ) × List (List ℤ)) →
      List (List (List ℕ) × List (List ℕ)) × List (List (List ℕ) × List (List ℕ))
  | [] => ([], [])
  | (A, B) :: rest =>
      let (Ap, An) := splitPosNeg2D A
      let (Bp, Bn) := splitPosNeg2D B
      let (posRest, negRest) := splitSignedMatPairs rest
      ((Ap, Bp) :: (An, Bn) :: posRest, (Ap, Bn) :: (An, Bp) :: negRest)

private lemma splitSignedPairs_forall2 {capA capB capC capD dCol bBits : ℕ} :
    ∀ (mps : List (List (List ℤ) × List (List ℤ)))
      (pps : List (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))),
      List.Forall₂ (fun mp pp =>
        IsPackedSignedMat2D capA capB dCol bBits mp.1 pp.1 ∧
        IsPackedSignedMat2D capC capD dCol bBits mp.2 pp.2) mps pps →
      List.Forall₂ (fun mp pp =>
        IsPackedMat2D capA capB dCol bBits mp.1 pp.1 ∧
        IsPackedMat2D capC capD dCol bBits mp.2 pp.2)
        (splitSignedMatPairs mps).1 (splitSignedPairs pps).1 ∧
      List.Forall₂ (fun mp pp =>
        IsPackedMat2D capA capB dCol bBits mp.1 pp.1 ∧
        IsPackedMat2D capC capD dCol bBits mp.2 pp.2)
        (splitSignedMatPairs mps).2 (splitSignedPairs pps).2
  | [], [], _ => ⟨List.Forall₂.nil, List.Forall₂.nil⟩
  | (A, B) :: mps, ((ap, an), (bp, bn)) :: pps, hrel => by
      cases hrel with
      | cons hp hrest =>
          rcases hp with ⟨⟨hap, han⟩, ⟨hbp, hbn⟩⟩
          rcases splitSignedPairs_forall2 mps pps hrest with ⟨hpos, hneg⟩
          dsimp only [splitSignedMatPairs, splitSignedPairs]
          exact ⟨List.Forall₂.cons ⟨hap, hbp⟩ (List.Forall₂.cons ⟨han, hbn⟩ hpos),
                 List.Forall₂.cons ⟨hap, hbn⟩ (List.Forall₂.cons ⟨han, hbp⟩ hneg)⟩

private lemma sum_splitSignedMatPairs :
    ∀ (mps : List (List (List ℤ) × List (List ℤ))) (k l : ℕ),
      (((splitSignedMatPairs mps).1.map
          (fun p => ((polyMul2DNat p.1 p.2).getD k []).getD l 0)).sum : ℤ) -
      (((splitSignedMatPairs mps).2.map
          (fun p => ((polyMul2DNat p.1 p.2).getD k []).getD l 0)).sum : ℤ) =
      (mps.map (fun p =>
        ∑ u ∈ Finset.range (k + 1),
          ∑ v ∈ Finset.range (l + 1),
            (p.1.getD u []).getD v 0 * (p.2.getD (k - u) []).getD (l - v) 0)).sum
  | [], _, _ => by simp [splitSignedMatPairs]
  | (A, B) :: rest, k, l => by
      simp only [splitSignedMatPairs, List.map_cons, List.sum_cons, Nat.cast_add]
      have ih := sum_splitSignedMatPairs rest k l
      have hterm :
          (((polyMul2DNat (splitPosNeg2D A).1 (splitPosNeg2D B).1).getD k []).getD l 0 : ℤ) +
          (((polyMul2DNat (splitPosNeg2D A).2 (splitPosNeg2D B).2).getD k []).getD l 0 : ℤ) -
          ((((polyMul2DNat (splitPosNeg2D A).1 (splitPosNeg2D B).2).getD k []).getD l 0 : ℤ) +
           (((polyMul2DNat (splitPosNeg2D A).2 (splitPosNeg2D B).1).getD k []).getD l 0 : ℤ)) =
          ∑ u ∈ Finset.range (k + 1),
            ∑ v ∈ Finset.range (l + 1),
              (A.getD u []).getD v 0 * (B.getD (k - u) []).getD (l - v) 0 := by
        rw [getD_polyMul2DNat, getD_polyMul2DNat, getD_polyMul2DNat, getD_polyMul2DNat]
        push_cast
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← getD_splitPosNeg2D A u v, ← getD_splitPosNeg2D B (k - u) (l - v)]
        ring
      linarith

theorem evalDot2DZWin_spec {capA capB capC capD dRow dCol bBits rLo rKeep cLo cKeep : ℕ}
    (hRow : capA + capC ≤ 2 ^ dRow) (hCol : capB + capD ≤ 2 ^ dCol)
    {mps : List (List (List ℤ) × List (List ℤ))}
    {pps : List (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))}
    (hrel : List.Forall₂ (fun mp pp =>
      IsPackedSignedMat2D capA capB dCol bBits mp.1 pp.1 ∧
      IsPackedSignedMat2D capC capD dCol bBits mp.2 pp.2) mps pps)
    {out : List (List ℤ)}
    (heval : evalDot2DZWin bBits (mkShifts dCol bBits) (mkShifts dRow (bBits * 2 ^ dCol))
      rLo rKeep cLo cKeep pps = some out)
    {i j : ℕ} (hi : i < rKeep) (hj : j < cKeep) :
    (out.getD i []).getD j 0 =
      (mps.map (fun p =>
        ∑ u ∈ Finset.range (rLo + i + 1),
          ∑ v ∈ Finset.range (cLo + j + 1),
            (p.1.getD u []).getD v 0 * (p.2.getD (rLo + i - u) []).getD (cLo + j - v) 0)).sum := by
  unfold evalDot2DZWin at heval
  rcases splitSignedPairs_forall2 mps pps hrel with ⟨hpos_rel, hneg_rel⟩
  cases hpos : evalDot2DNatWin bBits (mkShifts dCol bBits) (mkShifts dRow (bBits * 2 ^ dCol))
      rLo rKeep cLo cKeep (splitSignedPairs pps).1 with
  | none => simp [hpos] at heval
  | some posMat =>
      cases hneg : evalDot2DNatWin bBits (mkShifts dCol bBits) (mkShifts dRow (bBits * 2 ^ dCol))
          rLo rKeep cLo cKeep (splitSignedPairs pps).2 with
      | none => simp [hpos, hneg] at heval
      | some negMat =>
          simp only [hpos, hneg, Option.some.injEq] at heval
          subst heval
          rw [getD_bMatSubNatToZ,
            evalDot2DNatWin_spec hRow hCol hpos_rel hpos hi hj,
            evalDot2DNatWin_spec hRow hCol hneg_rel hneg hi hj,
            sum_splitSignedMatPairs]

end TruthMines.UnconditionalPrimeGaps
