import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.ConwayNinetyNineGraph.Basic
import TruthMines.ConwayNinetyNineGraph.CubicSurfaceCert

/-!
# Rank-Six Pure-Triangle Gram Classification and Cubic-Surface Embedding

For any set `I₀` of isolated vertices ("pure triangles") of the partial-pair graph `H` of a
33-triangle partition of a Conway 99-graph, the integer Gram matrix
`G₁ = 3 • 1 + J - 3 • A₀` (`4` on the diagonal, `-2` on edges of `H₀`, `1` on non-edges) satisfies
`W₀ * W₀ᵀ = 21 • G₁` for rows `W₀ i` lying in a subspace of dimension `d ≤ 6`.

Using the kernel-verified stepwise certificates in `CubicSurfaceCert.lean`, this module proves:

* `cubicSurfaceLinesGraph`: the `27`-vertex intersection graph of the `27` lines on a smooth cubic
  surface (`srg(27, 10, 1, 5)`, complement of the Schläfli graph), satisfying
  `A_sig * A_sig = 5 • 1 + 5 • J - 4 • A_sig` and `G_sig * G_sig = 18 • G_sig`;
* `pure_gram_card_le_fifteen_of_rank_le_five`: whenever the ambient subspace has `finrank ≤ 5`,
  `Fintype.card I₀ ≤ 15`;
* `pure_gram_embeds_in_cubicSurface`: whenever the ambient subspace has `finrank ≤ 6`, `H₀` embeds
  as an induced subgraph into `cubicSurfaceLinesGraph` (and therefore `Fintype.card I₀ ≤ 27`).
-/

set_option autoImplicit false

namespace TruthMines.ConwayNinetyNineGraph

open scoped BigOperators Matrix

/-! ## Bridging helpers from `List` certificates to `Fin` sums -/

theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem list_all_range_mem {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true)
    {i : Nat} (hi : i < n) : p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem list_all_mem {α : Type} {l : List α} {p : α → Bool} (h : l.all p = true)
    {x : α} (hx : x ∈ l) : p x = true := by
  rw [List.all_eq_true] at h
  exact h x hx

theorem listGet_lt_mem {α : Type} : ∀ (l : List α) (i : Nat) (d : α),
    i < l.length → listGet l i d ∈ l
  | [], _, _, hi => by simp at hi
  | x :: _, 0, _, _ => by simp [listGet]
  | _ :: xs, n + 1, d, hi => by
      simp only [List.length_cons] at hi
      exact List.mem_cons_of_mem _ (listGet_lt_mem xs n d (by omega))

theorem list_foldl_range_eq_sum (d : Nat) (f : Nat → Int) :
    (List.range d).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin d, f k.1 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Fin.sum_univ_castSucc]
      rfl

theorem dotVecList_map_range : ∀ (n start : Nat) (u : Nat → Int) (f : Nat → Int),
    dotVecList start u (((List.range n).map (· + start)).map f) =
      ∑ k : Fin n, u (k.1 + start) * f (k.1 + start)
  | 0, _, _, _ => by simp [dotVecList]
  | n + 1, start, u, f => by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, Nat.zero_add, List.map_map, dotVecList]
      have hmap : List.map (f ∘ (fun x => x + start) ∘ (· + 1)) (List.range n) =
          List.map f (List.map (· + (start + 1)) (List.range n)) := by
        rw [List.map_map]
        congr 1
        funext x
        simp only [Function.comp_apply]
        congr 1
        omega
      rw [hmap, dotVecList_map_range n (start + 1) u f, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_add, Fin.val_succ]
      have hshift : ∀ k : Fin n, k.1 + 1 + start = k.1 + (start + 1) := fun _ => by omega
      simp_rw [hshift]

theorem quadBilin_eq_sum (d : Nat) (M : List (List Int)) (u v : Nat → Int) :
    quadBilin d M u v =
      ∑ i : Fin d, ∑ j : Fin d, u i.1 * listGet (listGet M i.1 []) j.1 0 * v j.1 := by
  unfold quadBilin matVecList
  have h1 := dotVecList_map_range d 0 u (fun i =>
    let row := listGet M i []
    (List.range d).foldl (fun acc j => acc + listGet row j 0 * v j) 0)
  have hr : List.map (· + 0) (List.range d) = List.range d := by
    induction d with
    | zero => rfl
    | succ m _ => simp [List.range_succ]
  rw [hr] at h1
  simp only [Nat.add_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [list_foldl_range_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## The `27`-line cubic-surface graph (`srg(27, 10, 1, 5)`) -/

theorem cubicAdjNat_irrefl {u : Nat} (hu : u < 27) : cubicAdjNat u u = false := by
  have h0 := checkCubicGraphProps_true
  unfold checkCubicGraphProps at h0
  simp only [Bool.and_eq_true] at h0
  have h1 := list_all_range_mem h0.1.1.1.1 hu
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact h1.1

theorem cubicAdjNat_symm {u v : Nat} (hu : u < 27) (hv : v < 27) :
    cubicAdjNat u v = cubicAdjNat v u := by
  have h0 := checkCubicGraphProps_true
  unfold checkCubicGraphProps at h0
  simp only [Bool.and_eq_true] at h0
  have h1 := list_all_range_mem h0.1.1.1.1 hu
  simp only [Bool.and_eq_true] at h1
  have h2 := list_all_range_mem h1.2 hv
  exact beq_iff_eq.mp h2

/-- The `27`-vertex intersection graph of the `27` lines on a smooth cubic surface
(`srg(27, 10, 1, 5)`, complement of the Schläfli graph). -/
def cubicSurfaceLinesGraph : SimpleGraph (Fin 27) where
  Adj u v := cubicAdjBool u v = true
  symm := ⟨fun u v h => by
    unfold cubicAdjBool at h ⊢
    rwa [cubicAdjNat_symm u.2 v.2] at h⟩
  loopless := ⟨fun u h => by
    unfold cubicAdjBool at h
    rw [cubicAdjNat_irrefl u.2] at h
    cases h⟩

instance : DecidableRel cubicSurfaceLinesGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (cubicAdjBool u v = true))

/-- The real Gram matrix `G_sig = 3 • 1 + J - 3 • A_sig` on `Fin 27`. -/
def cubicGramMatrix : Matrix (Fin 27) (Fin 27) ℝ :=
  Matrix.of fun u v => (cubicGramNat u.1 v.1 : ℝ)

/-- The real matrix `K_sig = 1 + J - A_sig` on `Fin 27`. -/
def cubicKMatrix : Matrix (Fin 27) (Fin 27) ℝ :=
  Matrix.of fun u v => (cubicKNat u.1 v.1 : ℝ)

theorem cubicGramMatrix_eq :
    cubicGramMatrix =
      (3 : ℝ) • (1 : Matrix (Fin 27) (Fin 27) ℝ) + onesMatrix (Fin 27) -
        (3 : ℝ) • cubicSurfaceLinesGraph.adjMatrix ℝ := by
  ext u v
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, onesMatrix_apply]
  simp only [cubicGramMatrix, cubicGramNat, Matrix.of_apply, smul_eq_mul]
  change (↑(if u.1 == v.1 then (4 : Int) else if cubicAdjNat u.1 v.1 then -2 else 1) : ℝ) =
    3 * (1 : Matrix (Fin 27) (Fin 27) ℝ) u v + 1 - 3 * if cubicAdjNat u.1 v.1 = true then 1 else 0
  by_cases huv : u = v
  · subst huv
    simp [cubicAdjNat_irrefl u.2]
    norm_num
  · have hne_val : (u.1 == v.1) = false := beq_false_of_ne (Fin.val_ne_of_ne huv)
    rw [Matrix.one_apply_ne huv, hne_val]
    cases h : cubicAdjNat u.1 v.1
    · simp
    · simp; norm_num

theorem cubicKMatrix_eq :
    cubicKMatrix =
      (1 : Matrix (Fin 27) (Fin 27) ℝ) + onesMatrix (Fin 27) -
        cubicSurfaceLinesGraph.adjMatrix ℝ := by
  ext u v
  rw [Matrix.sub_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply]
  simp only [cubicKMatrix, cubicKNat, Matrix.of_apply]
  change (↑(if u.1 == v.1 then (2 : Int) else if cubicAdjNat u.1 v.1 then 0 else 1) : ℝ) =
    (1 : Matrix (Fin 27) (Fin 27) ℝ) u v + 1 - if cubicAdjNat u.1 v.1 = true then 1 else 0
  by_cases huv : u = v
  · subst huv
    simp [cubicAdjNat_irrefl u.2]
    norm_num
  · have hne_val : (u.1 == v.1) = false := beq_false_of_ne (Fin.val_ne_of_ne huv)
    rw [Matrix.one_apply_ne huv, hne_val]
    cases h : cubicAdjNat u.1 v.1 <;> simp

theorem cubicGramMatrix_transpose : cubicGramMatrixᵀ = cubicGramMatrix := by
  rw [cubicGramMatrix_eq, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, onesMatrix_transpose, Matrix.transpose_smul,
    SimpleGraph.transpose_adjMatrix]

theorem cubicKMatrix_transpose : cubicKMatrixᵀ = cubicKMatrix := by
  rw [cubicKMatrix_eq, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
    onesMatrix_transpose, SimpleGraph.transpose_adjMatrix]

/-- Exact idempotent-scaled square `G_sig * G_sig = 18 • G_sig`. -/
theorem cubicGramMatrix_mul_self :
    cubicGramMatrix * cubicGramMatrix = (18 : ℝ) • cubicGramMatrix := by
  have h0 := checkCubicGraphProps_true
  unfold checkCubicGraphProps at h0
  simp only [Bool.and_eq_true] at h0
  have hgsq := h0.2
  ext u v
  have hu := list_all_range_mem hgsq u.2
  have huv := beq_iff_eq.mp (list_all_range_mem hu v.2)
  rw [list_foldl_range_eq_sum] at huv
  have hcast : ((∑ k : Fin 27, cubicGramNat u.1 k.1 * cubicGramNat k.1 v.1 : Int) : ℝ) =
      ((18 * cubicGramNat u.1 v.1 : Int) : ℝ) := by
    exact congr_arg (Int.cast : Int → ℝ) huv
  push_cast at hcast
  simpa [Matrix.mul_apply, cubicGramMatrix] using hcast

/-- `G_sig` is positive semidefinite: `0 ≤ ∑ u, ∑ v, x u * G_sig u v * x v` for all `x`. -/
theorem cubicGramMatrix_posSemidef (x : Fin 27 → ℝ) :
    0 ≤ ∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v := by
  have hsq : (18 : ℝ) * (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v) =
      ∑ w : Fin 27, (∑ u : Fin 27, x u * cubicGramMatrix u w) ^ 2 := by
    have h18 : ∀ u v : Fin 27, (18 : ℝ) * cubicGramMatrix u v =
        ∑ w : Fin 27, cubicGramMatrix u w * cubicGramMatrix v w := by
      intro u v
      have hm := congr_fun (congr_fun cubicGramMatrix_mul_self u) v
      have hsym : ∀ w : Fin 27,
          cubicGramMatrix u w * cubicGramMatrix w v =
            cubicGramMatrix u w * cubicGramMatrix v w := by
        intro w
        have hwv : cubicGramMatrix w v = cubicGramMatrix v w :=
          congr_fun (congr_fun cubicGramMatrix_transpose v) w
        rw [hwv]
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at hm
      simp_rw [hsym] at hm
      exact hm.symm
    calc
      (18 : ℝ) * (∑ u : Fin 27, ∑ v : Fin 27, x u * cubicGramMatrix u v * x v)
        = ∑ u : Fin 27, ∑ v : Fin 27, x u * ((18 : ℝ) * cubicGramMatrix u v) * x v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ u : Fin 27, ∑ v : Fin 27, ∑ w : Fin 27,
            (x u * cubicGramMatrix u w) * (x v * cubicGramMatrix v w) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [h18 u v, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w : Fin 27, (∑ u : Fin 27, x u * cubicGramMatrix u w) ^ 2 := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext u
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
  have hnonneg : 0 ≤ ∑ w : Fin 27, (∑ u : Fin 27, x u * cubicGramMatrix u w) ^ 2 :=
    Finset.sum_nonneg fun w _ => sq_nonneg _
  linarith

/-- Row sum of `K_sig` equals `18` at every vertex `u : Fin 27`. -/
theorem sum_cubicKMatrix_row (u : Fin 27) :
    (∑ w : Fin 27, cubicKMatrix u w) = 18 := by
  have h0 := checkCubicInterpAndAllBinary_true
  unfold checkCubicInterpAndAllBinary at h0
  simp only [Bool.and_eq_true] at h0
  have hu := beq_iff_eq.mp (list_all_range_mem h0.1.1 u.2)
  rw [list_foldl_range_eq_sum] at hu
  have hcast := congr_arg (Int.cast : Int → ℝ) hu
  push_cast at hcast
  simpa [cubicKMatrix] using hcast

/-- Strongly regular adjacency equation `A_sig * A_sig = 5 • 1 + 5 • J - 4 • A_sig` of
`srg(27, 10, 1, 5)`. -/
theorem cubicSurfaceLinesGraph_adjMatrix_sq :
    cubicSurfaceLinesGraph.adjMatrix ℝ * cubicSurfaceLinesGraph.adjMatrix ℝ =
      (5 : ℝ) • (1 : Matrix (Fin 27) (Fin 27) ℝ) + (5 : ℝ) • onesMatrix (Fin 27) -
        (4 : ℝ) • cubicSurfaceLinesGraph.adjMatrix ℝ := by
  have hA : cubicSurfaceLinesGraph.adjMatrix ℝ =
      (1 : Matrix (Fin 27) (Fin 27) ℝ) + (1 / 3 : ℝ) • onesMatrix (Fin 27) -
        (1 / 3 : ℝ) • cubicGramMatrix := by
    rw [cubicGramMatrix_eq]
    ext u v
    by_cases hadj : cubicSurfaceLinesGraph.Adj u v <;>
      simp [SimpleGraph.adjMatrix_apply, hadj] <;> ring
  have h3K : (3 : ℝ) • cubicKMatrix = cubicGramMatrix + (2 : ℝ) • onesMatrix (Fin 27) := by
    rw [cubicKMatrix_eq, cubicGramMatrix_eq]
    ext u v
    by_cases hadj : cubicSurfaceLinesGraph.Adj u v <;>
      simp [SimpleGraph.adjMatrix_apply, hadj] <;> ring
  have hGJ : cubicGramMatrix * onesMatrix (Fin 27) = 0 := by
    ext u v
    have hKsum := sum_cubicKMatrix_row u
    have hrel : ∀ w : Fin 27, cubicGramMatrix u w = 3 * cubicKMatrix u w - 2 := by
      intro w
      have hw := congr_fun (congr_fun h3K u) w
      simp only [Matrix.smul_apply, Matrix.add_apply, onesMatrix_apply, smul_eq_mul] at hw
      linarith
    simp only [Matrix.mul_apply, onesMatrix_apply, mul_one, Matrix.zero_apply]
    simp_rw [hrel]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hKsum]
    simp
    norm_num
  have hJG : onesMatrix (Fin 27) * cubicGramMatrix = 0 := by
    rw [← cubicGramMatrix_transpose, ← onesMatrix_transpose (Fin 27), ← Matrix.transpose_mul,
      hGJ, Matrix.transpose_zero]
  have hJJ : onesMatrix (Fin 27) * onesMatrix (Fin 27) = (27 : ℝ) • onesMatrix (Fin 27) := by
    ext u v; simp [Matrix.mul_apply]
  rw [hA]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
    cubicGramMatrix_mul_self, hGJ, hJG, hJJ, smul_zero, add_zero, sub_zero]
  ext u v; simp; ring

/-! ## Pure-triangle `{4; 1, -2}` Gram matrices and positive-definite classification -/

/-- Integer `{4; 1, -2}` Gram entry of a simple graph `H₀`. -/
def pureGramInt {I₀ : Type*} [DecidableEq I₀] (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    (i j : I₀) : Int :=
  if i = j then 4 else if H₀.Adj i j then -2 else 1

/-- Real `{4; 1, -2}` Gram matrix `3 • 1 + J - 3 • A₀` of a simple graph `H₀`. -/
def pureGramMatrix {I₀ : Type*} [DecidableEq I₀] (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj] :
    Matrix I₀ I₀ ℝ :=
  Matrix.of fun i j => (pureGramInt H₀ i j : ℝ)

theorem pureGramMatrix_eq {I₀ : Type*} [DecidableEq I₀] (H₀ : SimpleGraph I₀)
    [DecidableRel H₀.Adj] :
    pureGramMatrix H₀ =
      (3 : ℝ) • (1 : Matrix I₀ I₀ ℝ) + onesMatrix I₀ - (3 : ℝ) • H₀.adjMatrix ℝ := by
  ext i j
  simp only [pureGramMatrix, pureGramInt, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, onesMatrix_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.irrefl]; norm_num
  · rw [Matrix.one_apply_ne hij]
    by_cases hadj : H₀.Adj i j
    · simp [hij, hadj]; norm_num
    · simp [hij, hadj]

/-- Strict positivity of a `d × d` integer Gram kernel on all nonzero integer vectors. -/
def IsPosDefIntGram {d : Nat} (G : Fin d → Fin d → Int) : Prop :=
  ∀ x : Fin d → Int, (∃ k : Fin d, x k ≠ 0) →
    0 < ∑ i : Fin d, ∑ j : Fin d, x i * G i j * x j

theorem checkCanonDim_of_le_six {d : Nat} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) :
    checkCanonDim d = true := by
  match d with
  | 1 => exact checkCanonDim_one
  | 2 => exact checkCanonDim_two
  | 3 => exact checkCanonDim_three
  | 4 => exact checkCanonDim_four
  | 5 => exact checkCanonDim_five
  | 6 => exact checkCanonDim_six
  | 0 => omega
  | n + 7 => omega

theorem checkTransitionsDim_of_bounds {d : Nat} (hd2 : 2 ≤ d) (hd6 : d ≤ 6) :
    checkTransitionsDim d = true := by
  match d with
  | 2 => exact checkTransitionsDim_two
  | 3 => exact checkTransitionsDim_three
  | 4 => exact checkTransitionsDim_four
  | 5 => exact checkTransitionsDim_five
  | 6 => exact checkTransitionsDim_six
  | 0 => omega
  | 1 => omega
  | n + 7 => omega

/-- Encoding of a Boolean predicate `P : Fin n → Bool` as a natural number `< 2 ^ n`. -/
def packBitMask : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
      (if P 0 then 1 else 0) + 2 * packBitMask (fun k : Fin n => P k.succ)

theorem packBitMask_lt : ∀ {n : Nat} (P : Fin n → Bool), packBitMask P < 1 <<< n
  | 0, _ => by simp [packBitMask]
  | n + 1, P => by
      have ih := packBitMask_lt (fun k : Fin n => P k.succ)
      have hshift : (1 <<< (n + 1)) = 2 * (1 <<< n) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      rw [hshift]
      unfold packBitMask
      cases P 0 <;> simp <;> omega

theorem packBitMask_testBit : ∀ {n : Nat} (P : Fin n → Bool) (k : Fin n),
    (((packBitMask P >>> k.1) &&& 1) == 1) = P k
  | 0, _, k => Fin.elim0 k
  | n + 1, P, k => by
      refine Fin.cases ?_ ?_ k
      · simp only [Fin.val_zero, Nat.shiftRight_zero, packBitMask]
        have hmod : ((if P 0 then 1 else 0) + 2 * packBitMask (fun j : Fin n => P j.succ)) &&& 1 =
            if P 0 then 1 else 0 := by
          rw [Nat.and_one_is_mod]
          cases P 0
          · simp
          · simp only [↓reduceIte]; omega
        rw [hmod]
        cases P 0 <;> rfl
      · intro j
        simp only [Fin.val_succ, packBitMask]
        have hdiv : (((if P 0 then 1 else 0) + 2 * packBitMask (fun i : Fin n => P i.succ)) >>>
            (j.1 + 1)) = (packBitMask (fun i : Fin n => P i.succ) >>> j.1) := by
          simp only [Nat.shiftRight_eq_div_pow]
          rw [Nat.add_comm j.1 1, Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul]
          have hd : ((if P 0 then 1 else 0) + 2 * packBitMask (fun i : Fin n => P i.succ)) / 2 =
              packBitMask (fun i : Fin n => P i.succ) := by
            cases P 0
            · simp
            · simp only [↓reduceIte]; omega
          rw [hd]
        rw [hdiv]
        exact packBitMask_testBit (fun i : Fin n => P i.succ) j

theorem extVecEntry_packBitMask {n : Nat} (P : Fin n → Bool) (k : Fin n) :
    extVecEntry (packBitMask P) k.1 = if P k then -2 else 1 := by
  unfold extVecEntry
  rw [packBitMask_testBit P k]

/-- Extend an equivalence `π₀ : Fin d ≃ Fin d` to `Fin (d + 1) ≃ Fin (d + 1)` fixing `Fin.last d`. -/
def extendEquivLast {d : Nat} (π₀ : Fin d ≃ Fin d) : Fin (d + 1) ≃ Fin (d + 1) where
  toFun := Fin.lastCases (Fin.last d) (fun i => (π₀ i).castSucc)
  invFun := Fin.lastCases (Fin.last d) (fun i => (π₀.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

/-- Stepwise canonicalization of any `d`-vertex (`1 ≤ d ≤ 6`) positive-definite `{4; 1, -2}` graph
into `canonClasses d`. -/
theorem canonize_posDef_gram :
    ∀ {d : Nat} (_hd1 : 1 ≤ d) (_hd6 : d ≤ 6) (HB : SimpleGraph (Fin d)) [DecidableRel HB.Adj],
      IsPosDefIntGram (pureGramInt HB) →
      ∃ (cIdx : Nat) (_hc : cIdx < (canonClasses d).length) (π : Fin d ≃ Fin d),
        ∀ i j : Fin d,
          pureGramInt HB (π i) (π j) =
            maskGram d (listGet (canonClasses d) cIdx dummyCanonClass).edgeMask i.1 j.1 := by
  intro d hd1 hd6
  induction d with
  | zero => omega
  | succ n ih =>
      intro HB _ hPD
      by_cases hn : n = 0
      · subst hn
        refine ⟨0, by decide, Equiv.refl (Fin 1), ?_⟩
        intro i j
        have hi : i = 0 := by ext; omega
        have hj : j = 0 := by ext; omega
        subst hi; subst hj
        rfl
      · have hn1 : 1 ≤ n := by omega
        have hn6 : n ≤ 6 := by omega
        have hdec_prev : DecidableRel (HB.comap (Fin.castSucc : Fin n → Fin (n + 1))).Adj :=
          fun i j => inferInstanceAs (Decidable (HB.Adj i.castSucc j.castSucc))
        have hPD_prev : IsPosDefIntGram
            (@pureGramInt (Fin n) _ (HB.comap (Fin.castSucc : Fin n → Fin (n + 1))) hdec_prev) := by
          intro x ⟨k, hxk⟩
          let xExt : Fin (n + 1) → Int := Fin.lastCases 0 x
          have hpos := hPD xExt ⟨k.castSucc, by simpa [xExt] using hxk⟩
          rw [Fin.sum_univ_castSucc] at hpos
          simp only [xExt, Fin.lastCases_last, zero_mul, Finset.sum_const_zero, add_zero] at hpos
          have hsum_eq :
              (∑ i : Fin n, ∑ j : Fin (n + 1),
                Fin.lastCases 0 x i.castSucc * pureGramInt HB i.castSucc j *
                  Fin.lastCases 0 x j) =
              ∑ i : Fin n, ∑ j : Fin n,
                x i * @pureGramInt (Fin n) _ (HB.comap (Fin.castSucc : Fin n → Fin (n + 1)))
                  hdec_prev i j * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.lastCases_last, mul_zero, add_zero, Fin.lastCases_castSucc]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hg : pureGramInt HB i.castSucc j.castSucc =
                @pureGramInt (Fin n) _ (HB.comap (Fin.castSucc : Fin n → Fin (n + 1)))
                  hdec_prev i j := by
              unfold pureGramInt
              simp [Fin.castSucc_inj]
            rw [hg]
          rwa [hsum_eq] at hpos
        obtain ⟨cPrevIdx, hcPrev, π₀, hπ₀⟩ :=
          @ih hn1 hn6 (HB.comap (Fin.castSucc : Fin n → Fin (n + 1))) hdec_prev hPD_prev
        let P : Fin n → Bool := fun b => decide (HB.Adj (π₀ b).castSucc (Fin.last n))
        let ext := packBitMask P
        have hext_lt : ext < 1 <<< n := packBitMask_lt P
        have htr := checkTransitionsDim_of_bounds (by omega : 2 ≤ n + 1) hd6
        unfold checkTransitionsDim at htr
        simp only [Nat.add_sub_cancel] at htr
        obtain ⟨_, htr2⟩ := bool_and_true htr
        have hrow_ok := list_all_range_mem htr2 hcPrev
        obtain ⟨_, hrow2⟩ := bool_and_true hrow_ok
        have hcell_ok := list_all_range_mem hrow2 hext_lt
        let cPrev := listGet (canonClasses n) cPrevIdx dummyCanonClass
        let row := listGet (stepTransitions (n + 1)) cPrevIdx []
        let gEntry (i j : Nat) : Int :=
          if i == j then 4
          else if i < n && j < n then maskGram n cPrev.edgeMask i j
          else if i == n then extVecEntry ext j
          else extVecEntry ext i
        let πExt := extendEquivLast π₀
        have hgEntry_eq : ∀ i j : Fin (n + 1),
            pureGramInt HB (πExt i) (πExt j) = gEntry i.1 j.1 := by
          intro i j
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · refine Fin.lastCases ?_ (fun j0 => ?_) j
            · simp [gEntry, pureGramInt]
            · have hlt : j0.1 < n := j0.2
              have hne : (n == j0.1) = false := beq_false_of_ne (by omega)
              have h1 : ¬ (πExt (Fin.last n) = πExt j0.castSucc) := by
                intro h; exact Fin.castSucc_ne_last j0 (πExt.injective h.symm)
              simp only [gEntry, Fin.val_last, Fin.val_castSucc, hne, lt_irrefl,
                beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
              rw [extVecEntry_packBitMask P j0]
              unfold pureGramInt P
              rw [ite_eq_right_iff.mpr fun h => (h1 h).elim]
              have hsym : HB.Adj (Fin.last n) (π₀ j0).castSucc ↔
                  HB.Adj (π₀ j0).castSucc (Fin.last n) :=
                ⟨fun h => HB.adj_symm h, fun h => HB.adj_symm h⟩
              simp [πExt, extendEquivLast, hsym]
          · refine Fin.lastCases ?_ (fun j0 => ?_) j
            · have hlt : i0.1 < n := i0.2
              have hne : (i0.1 == n) = false := beq_false_of_ne (by omega)
              have h1 : ¬ (πExt i0.castSucc = πExt (Fin.last n)) := by
                intro h; exact Fin.castSucc_ne_last i0 (πExt.injective h)
              simp only [gEntry, Fin.val_castSucc, Fin.val_last, hne, lt_irrefl,
                Bool.false_eq_true, ↓reduceIte]
              rw [extVecEntry_packBitMask P i0]
              unfold pureGramInt P
              rw [ite_eq_right_iff.mpr fun h => (h1 h).elim]
              simp [πExt, extendEquivLast]
            · by_cases hij : i0 = j0
              · subst hij
                simp [gEntry, pureGramInt]
              · have hne_val : (i0.1 == j0.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
                have hboth : (i0.1 < n && j0.1 < n) = true := by simp [i0.2, j0.2]
                simp only [gEntry, Fin.val_castSucc, hne_val, hboth, Bool.false_eq_true,
                  ↓reduceIte]
                rw [← hπ₀ i0 j0]
                unfold pureGramInt
                simp [πExt, extendEquivLast, Fin.castSucc_inj]
        -- Case split on `listGet row ext none`.
        generalize hmatch :
          listGet (listGet (stepTransitions (n + 1)) cPrevIdx []) ext none = cell at hcell_ok
        cases cell with
        | none =>
            obtain ⟨hcPrev_det_b, hle_b⟩ := bool_and_true hcell_ok
            have hcPrev_det : cPrev.det > 0 := decide_eq_true_eq.mp hcPrev_det_b
            have hle : (List.range (n + 1)).foldl (fun acc i =>
                acc + (List.range (n + 1)).foldl
                  (fun acc2 j => acc2 +
                    (if i < n then
                      - ((List.range n).foldl (fun acc l =>
                          acc + listGet (listGet cPrev.adjugate i []) l 0 * extVecEntry ext l) 0)
                    else cPrev.det) * gEntry i j *
                    (if j < n then
                      - ((List.range n).foldl (fun acc l =>
                          acc + listGet (listGet cPrev.adjugate j []) l 0 * extVecEntry ext l) 0)
                    else cPrev.det)) 0) 0 ≤ 0 := decide_eq_true_eq.mp hle_b
            let x (k : Nat) : Int :=
              if k < n then
                - ((List.range n).foldl (fun acc l =>
                    acc + listGet (listGet cPrev.adjugate k []) l 0 * extVecEntry ext l) 0)
              else cPrev.det
            let y : Fin (n + 1) → Int := fun r => x (πExt.symm r).1
            have hy_nz : ∃ r : Fin (n + 1), y r ≠ 0 := by
              refine ⟨πExt (Fin.last n), ?_⟩
              simp only [y, Equiv.symm_apply_apply, Fin.val_last, x, lt_irrefl, ↓reduceIte]
              omega
            have hpos := hPD y hy_nz
            have hq_eq : (∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
                y r * pureGramInt HB r s * y s) =
                (List.range (n + 1)).foldl (fun acc i =>
                  acc + (List.range (n + 1)).foldl
                    (fun acc2 j => acc2 + x i * gEntry i j * x j) 0) 0 := by
              rw [list_foldl_range_eq_sum]
              simp_rw [list_foldl_range_eq_sum]
              rw [← πExt.sum_comp]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← πExt.sum_comp]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [y, hgEntry_eq i j]
            have hcontra : (∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
                y r * pureGramInt HB r s * y s) ≤ 0 := by
              rw [hq_eq]
              exact hle
            omega
        | some pair =>
            rcases pair with ⟨tIdx, perm⟩
            obtain ⟨htIdx_b, hrest1⟩ := bool_and_true hcell_ok
            obtain ⟨hplen_surj, hgram_all⟩ := bool_and_true hrest1
            obtain ⟨hplen_b, hsurj_all⟩ := bool_and_true hplen_surj
            have htIdx : tIdx < (canonClasses (n + 1)).length := decide_eq_true_eq.mp htIdx_b
            have hplen : perm.length = n + 1 := beq_iff_eq.mp hplen_b
            -- Build equivalence `π₁ : Fin (n + 1) ≃ Fin (n + 1)` from `perm`.
            have hperm_lt : ∀ i : Fin (n + 1), listGet perm i.1 0 < n + 1 := by
              -- Every `k < n + 1` occurs in `perm` (`perm.length = n + 1`), Wait:
              -- let's use the right-inverse `inv k := index of k in perm`!
              -- Wait: if every `k < n + 1` occurs at SOME index `j < perm.length = n + 1`,
              -- then `j ↦ listGet perm j 0` maps a subset of `Fin (n+1)` onto `0..n`, so by
              -- cardinality ALL `n + 1` elements of `perm` must be `< n + 1` and distinct!
              intro i
              -- Even simpler: find for each `k : Fin (n+1)` an index `j : Fin (n+1)` with
              -- `listGet perm j.1 0 = k.1`; that right-inverse `g : Fin (n+1) → Fin (n+1)` is
              -- injective, hence surjective on `Fin (n+1)`, so `i = g k` for some `k`, hence
              -- `listGet perm i.1 0 = k.1 < n + 1`!!
              have hex : ∀ k : Fin (n + 1), ∃ j : Fin (n + 1), listGet perm j.1 0 = k.1 := by
                intro k
                have hk := list_all_range_mem hsurj_all k.2
                rw [List.any_eq_true] at hk
                rcases hk with ⟨v, hv_mem, hvk⟩
                have hveq : v = k.1 := beq_iff_eq.mp hvk
                subst hveq
                have hget : ∀ (l : List Nat) {x : Nat}, x ∈ l →
                    ∃ idx : Nat, idx < l.length ∧ listGet l idx 0 = x := by
                  intro l
                  induction l with
                  | nil => intro _ h; cases h
                  | cons a as ihl =>
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hmem
                      · exact ⟨0, by simp, rfl⟩
                      · obtain ⟨idx, hlt, heq⟩ := ihl hmem
                        exact ⟨idx + 1, by simp; omega, heq⟩
                obtain ⟨idx, hlt, heq⟩ := hget perm hv_mem
                rw [hplen] at hlt
                exact ⟨⟨idx, hlt⟩, heq⟩
              choose g hg using hex
              have hg_inj : Function.Injective g := by
                intro k1 k2 heq
                apply Fin.ext
                rw [← hg k1, ← hg k2, heq]
              have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
              obtain ⟨k, rfl⟩ := hg_surj i
              rw [hg k]
              exact k.2
            let fPerm : Fin (n + 1) → Fin (n + 1) := fun i => ⟨listGet perm i.1 0, hperm_lt i⟩
            have hfPerm_surj : Function.Surjective fPerm := by
              intro k
              have hk := list_all_range_mem hsurj_all k.2
              rw [List.any_eq_true] at hk
              rcases hk with ⟨v, hv_mem, hvk⟩
              have hveq : v = k.1 := beq_iff_eq.mp hvk
              subst hveq
              have hget : ∀ (l : List Nat) {x : Nat}, x ∈ l →
                  ∃ idx : Nat, idx < l.length ∧ listGet l idx 0 = x := by
                intro l
                induction l with
                | nil => intro _ h; cases h
                | cons a as ihl =>
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | hmem
                    · exact ⟨0, by simp, rfl⟩
                    · obtain ⟨idx, hlt, heq⟩ := ihl hmem
                      exact ⟨idx + 1, by simp; omega, heq⟩
              obtain ⟨idx, hlt, heq⟩ := hget perm hv_mem
              rw [hplen] at hlt
              refine ⟨⟨idx, hlt⟩, ?_⟩
              ext; exact heq
            have hfPerm_bij : Function.Bijective fPerm :=
              ⟨Finite.injective_iff_surjective.mpr hfPerm_surj, hfPerm_surj⟩
            let π₁ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective fPerm hfPerm_bij
            refine ⟨tIdx, htIdx, π₁.trans πExt, ?_⟩
            intro i j
            simp only [Equiv.trans_apply]
            rw [hgEntry_eq (π₁ i) (π₁ j)]
            have hi_all := list_all_range_mem hgram_all i.2
            have hij_eq := beq_iff_eq.mp (list_all_range_mem hi_all j.2)
            exact hij_eq

/-! ## Basis extraction and embedding of rank-`≤ 6` pure-triangle graphs into `Fin 27` -/

/-- Extract a maximal linearly independent row basis `b : Fin d₀ ↪ I₀` (`d₀ ≤ d`) from a matrix
`W₀ : Matrix I₀ (Fin m) ℝ` whose rows lie in a subspace `U` of `finrank ≤ d`. -/
theorem exists_row_basis_of_finrank_le {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {m d : Nat} (W₀ : Matrix I₀ (Fin m) ℝ) (U : Submodule ℝ (Fin m → ℝ))
    (hrows : ∀ i : I₀, W₀ i ∈ U) (hdim : Module.finrank ℝ U ≤ d) :
    ∃ (d₀ : Nat) (_hd₀ : d₀ ≤ d) (b : Fin d₀ ↪ I₀),
      LinearIndependent ℝ (fun k : Fin d₀ => W₀ (b k)) ∧
        ∀ i : I₀, W₀ i ∈ Submodule.span ℝ (Set.range fun k : Fin d₀ => W₀ (b k)) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range W₀)
  let _ : Fintype s := Set.Finite.fintype ((Set.finite_range W₀).subset hs_sub)
  let eFin : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hpick : ∀ k : Fin (Fintype.card s), ∃ i : I₀, W₀ i = (eFin k).1 := fun k =>
    hs_sub (eFin k).2
  choose bFun hbFun using hpick
  have hb_inj : Function.Injective bFun := by
    intro k1 k2 h
    apply eFin.injective
    apply Subtype.ext
    rw [← hbFun k1, ← hbFun k2, h]
  let b : Fin (Fintype.card s) ↪ I₀ := ⟨bFun, hb_inj⟩
  have hli : LinearIndependent ℝ (fun k : Fin (Fintype.card s) => W₀ (b k)) := by
    have heq : (fun k : Fin (Fintype.card s) => W₀ (b k)) =
        ((↑) : s → (Fin m → ℝ)) ∘ eFin := by
      funext k; exact hbFun k
    rw [heq]
    exact hs_li.comp eFin eFin.injective
  have hli_U : LinearIndependent ℝ
      (fun k : Fin (Fintype.card s) => (⟨W₀ (b k), hrows (b k)⟩ : U)) := by
    have hcomp : ((↑) : U → (Fin m → ℝ)) ∘
        (fun k : Fin (Fintype.card s) => (⟨W₀ (b k), hrows (b k)⟩ : U)) =
        fun k : Fin (Fintype.card s) => W₀ (b k) := rfl
    exact LinearIndependent.of_comp U.subtype hli
  have hcard_le : Fintype.card s ≤ d := by
    have : FiniteDimensional ℝ U := Module.Finite.of_basis (Module.Free.chooseBasis ℝ U)
    have hle_U : Fintype.card (Fin (Fintype.card s)) ≤ Module.finrank ℝ U :=
      LinearIndependent.fintype_card_le_finrank hli_U
    rw [Fintype.card_fin] at hle_U
    omega
  refine ⟨Fintype.card s, hcard_le, b, hli, ?_⟩
  intro i
  have hrange : Set.range (fun k : Fin (Fintype.card s) => W₀ (b k)) = s := by
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      change W₀ (bFun k) ∈ s
      rw [hbFun k]; exact (eFin k).2
    · intro hvs
      refine ⟨eFin.symm ⟨v, hvs⟩, ?_⟩
      change W₀ (bFun _) = v
      rw [hbFun]; simp
  rw [hrange, hs_span]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Adjugate bilinear formula for any graph `H₀` with `W₀ * W₀ᵀ = 21 • pureGramMatrix H₀`. -/
theorem adjugate_bilin_of_row_basis {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    {m d₀ : Nat} (W₀ : Matrix I₀ (Fin m) ℝ)
    (hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀)
    (b : Fin d₀ ↪ I₀)
    (hspan : ∀ i : I₀, W₀ i ∈ Submodule.span ℝ (Set.range fun k : Fin d₀ => W₀ (b k)))
    (c : CanonPDClass) (_hdim : c.dim = d₀)
    (hinv : ∀ k l : Fin d₀,
      (∑ r : Fin d₀,
        listGet (listGet c.adjugate k.1 []) r.1 0 * pureGramInt H₀ (b r) (b l)) =
        if k = l then c.det else 0)
    (hsym_adj : ∀ k l : Fin d₀,
      listGet (listGet c.adjugate k.1 []) l.1 0 = listGet (listGet c.adjugate l.1 []) k.1 0) :
    ∀ i j : I₀,
      c.det * pureGramInt H₀ i j =
        quadBilin d₀ c.adjugate
          (fun k => if h : k < d₀ then pureGramInt H₀ i (b ⟨k, h⟩) else 0)
          (fun l => if h : l < d₀ then pureGramInt H₀ j (b ⟨l, h⟩) else 0) := by
  have hdot : ∀ x y : I₀, (∑ r : Fin m, W₀ x r * W₀ y r) = (21 : ℝ) * (pureGramInt H₀ x y : ℝ) := by
    intro x y
    have h := congr_fun (congr_fun hWW x) y
    simpa [Matrix.mul_apply, pureGramMatrix] using h
  -- Express every `W₀ i` as `∑ k : Fin d₀, coeff i k • W₀ (b k)`.
  have hex_coeff : ∀ i : I₀, ∃ coeff : Fin d₀ → ℝ,
      W₀ i = ∑ k : Fin d₀, coeff k • W₀ (b k) := by
    intro i
    have hmem := hspan i
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem with ⟨f, hf⟩
    refine ⟨fun k => f k, ?_⟩
    rw [← hf, Finsupp.sum_fintype]
    · intro _; exact zero_smul _ _
  choose coeff hcoeff using hex_coeff
  let adjEntry (r k : Fin d₀) : Int := listGet (listGet c.adjugate r.1 []) k.1 0
  have hdet_coeff : ∀ (i : I₀) (k : Fin d₀),
      (c.det : ℝ) * coeff i k =
        ∑ r : Fin d₀, (pureGramInt H₀ i (b r) : ℝ) * (adjEntry r k : ℝ) := by
    intro i k
    have h_ip : ∀ r : Fin d₀,
        (pureGramInt H₀ i (b r) : ℝ) = ∑ s : Fin d₀, coeff i s * (pureGramInt H₀ (b s) (b r) : ℝ) := by
      intro r
      have hd := hdot i (b r)
      rw [hcoeff i] at hd
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hd
      rw [Finset.sum_comm] at hd
      have hd2 : (∑ x : Fin d₀, ∑ y : Fin m, coeff i x * W₀ (b x) y * W₀ (b r) y) =
          (21 : ℝ) * ∑ s : Fin d₀, coeff i s * (pureGramInt H₀ (b s) (b r) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsr := hdot (b s) (b r)
        have hpull : (∑ y : Fin m, coeff i s * W₀ (b s) y * W₀ (b r) y) =
            coeff i s * (∑ y : Fin m, W₀ (b s) y * W₀ (b r) y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hpull, hsr]
        ring
      rw [hd2] at hd
      linarith
    simp_rw [h_ip]
    calc
      (c.det : ℝ) * coeff i k
        = ∑ s : Fin d₀, coeff i s * (if k = s then (c.det : ℝ) else 0) := by
            simp [mul_comm (c.det : ℝ)]
      _ = ∑ s : Fin d₀, coeff i s *
            (∑ r : Fin d₀, (adjEntry k r : ℝ) * (pureGramInt H₀ (b r) (b s) : ℝ)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1
            have hi := congr_arg (Int.cast : Int → ℝ) (hinv k s)
            push_cast at hi
            simpa [adjEntry] using hi.symm
      _ = ∑ r : Fin d₀, (∑ s : Fin d₀, coeff i s * (pureGramInt H₀ (b s) (b r) : ℝ)) *
            (adjEntry r k : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            have hsym_gram : pureGramInt H₀ (b r) (b s) = pureGramInt H₀ (b s) (b r) := by
              unfold pureGramInt
              by_cases hrs : b r = b s
              · simp [hrs]
              · have hne : b s ≠ b r := Ne.symm hrs
                have hadj : H₀.Adj (b r) (b s) ↔ H₀.Adj (b s) (b r) :=
                  ⟨fun h => H₀.adj_symm h, fun h => H₀.adj_symm h⟩
                simp [hrs, hne, hadj]
            have hadj_sym : adjEntry k r = adjEntry r k := hsym_adj k r
            rw [hadj_sym, hsym_gram]
            ring
  intro i j
  rw [quadBilin_eq_sum]
  -- Cast to `ℝ`, use `hdot i j` and `hdet_coeff`, and cast back to `ℤ`.
  have hreal : ((c.det * pureGramInt H₀ i j : Int) : ℝ) =
      ((∑ k : Fin d₀, ∑ l : Fin d₀,
        (if h : k.1 < d₀ then pureGramInt H₀ i (b ⟨k.1, h⟩) else 0) *
          listGet (listGet c.adjugate k.1 []) l.1 0 *
          (if h : l.1 < d₀ then pureGramInt H₀ j (b ⟨l.1, h⟩) else 0) : Int) : ℝ) := by
    have hij_gram : (pureGramInt H₀ i j : ℝ) =
        ∑ k : Fin d₀, coeff i k * (pureGramInt H₀ (b k) j : ℝ) := by
      have hd := hdot i j
      rw [hcoeff i] at hd
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hd
      rw [Finset.sum_comm] at hd
      have hd2 : (∑ k : Fin d₀, ∑ y : Fin m, coeff i k * W₀ (b k) y * W₀ j y) =
          (21 : ℝ) * ∑ k : Fin d₀, coeff i k * (pureGramInt H₀ (b k) j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkj := hdot (b k) j
        have hpull : (∑ y : Fin m, coeff i k * W₀ (b k) y * W₀ j y) =
            coeff i k * (∑ y : Fin m, W₀ (b k) y * W₀ j y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hpull, hkj]; ring
      rw [hd2] at hd
      linarith
    push_cast
    rw [hij_gram, Finset.mul_sum]
    have hstep :
        (∑ k : Fin d₀, (c.det : ℝ) * (coeff i k * (pureGramInt H₀ (b k) j : ℝ))) =
          ∑ k : Fin d₀, ((c.det : ℝ) * coeff i k) * (pureGramInt H₀ j (b k) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym_g : pureGramInt H₀ (b k) j = pureGramInt H₀ j (b k) := by
        unfold pureGramInt
        by_cases h : b k = j
        · subst h; simp
        · have hne : j ≠ b k := Ne.symm h
          have hadj : H₀.Adj (b k) j ↔ H₀.Adj j (b k) :=
            ⟨fun ha => H₀.adj_symm ha, fun ha => H₀.adj_symm ha⟩
          simp [h, hne, hadj]
      rw [hsym_g]; ring
    rw [hstep]
    simp_rw [hdet_coeff i, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    simp [adjEntry, r.2, k.2]
  exact Int.cast_injective hreal

/-- Core classification and embedding theorem for any rank-`≤ 6` `{4; 1, -2}` pure-triangle graph:
if `W₀ * W₀ᵀ = 21 • pureGramMatrix H₀` with rows of `W₀` lying in a subspace `U` of
`finrank ≤ d` (`d ≤ 6`), then `H₀` embeds as an induced subgraph into `cubicSurfaceLinesGraph`,
and moreover `Fintype.card I₀ ≤ 15` whenever `d ≤ 5`. -/
theorem pure_gram_embeds_and_bounds {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    {m d : Nat} (hd6 : d ≤ 6) (W₀ : Matrix I₀ (Fin m) ℝ) (U : Submodule ℝ (Fin m → ℝ))
    (hrows : ∀ i : I₀, W₀ i ∈ U) (hdim : Module.finrank ℝ U ≤ d)
    (hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀) :
    (d ≤ 5 → Fintype.card I₀ ≤ 15) ∧
      ∃ f : I₀ ↪ Fin 27, ∀ i j : I₀, H₀.Adj i j ↔ cubicSurfaceLinesGraph.Adj (f i) (f j) := by
  obtain ⟨d₀, hd₀_le_d, b₀, hli₀, hspan₀⟩ := exists_row_basis_of_finrank_le W₀ U hrows hdim
  by_cases hd₀_zero : d₀ = 0
  · subst hd₀_zero
    have hempty : IsEmpty I₀ := by
      refine ⟨fun i => ?_⟩
      have hmem := hspan₀ i
      have hrange_empty : (Set.range fun k : Fin 0 => W₀ (b₀ k)) = ∅ := by
        ext x; simp
      rw [hrange_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      have hd := congr_fun (congr_fun hWW i) i
      simp [Matrix.mul_apply, hmem, pureGramMatrix, pureGramInt] at hd
    refine ⟨fun _ => by simp [Fintype.card_eq_zero], ?_⟩
    refine ⟨⟨fun i => (IsEmpty.false i).elim, fun i => (IsEmpty.false i).elim⟩,
      fun i => (IsEmpty.false i).elim⟩
  · have hd₀_pos : 1 ≤ d₀ := by omega
    have hd₀6 : d₀ ≤ 6 := by omega
    have hdec_b : DecidableRel (H₀.comap b₀).Adj :=
      fun k l => inferInstanceAs (Decidable (H₀.Adj (b₀ k) (b₀ l)))
    have hPD : IsPosDefIntGram (@pureGramInt (Fin d₀) _ (H₀.comap b₀) hdec_b) := by
      intro x ⟨k₀, hxk₀⟩
      have hne_vec : (∑ k : Fin d₀, (x k : ℝ) • W₀ (b₀ k)) ≠ 0 := by
        intro hzero
        have hlin := (Fintype.linearIndependent_iff.mp hli₀) (fun k => (x k : ℝ)) hzero k₀
        exact hxk₀ (Int.cast_eq_zero.mp hlin)
      have hnorm_pos : 0 < ∑ r : Fin m, ((∑ k : Fin d₀, (x k : ℝ) • W₀ (b₀ k)) r) ^ 2 := by
        by_contra hle
        have hle' : ∑ r : Fin m, ((∑ k : Fin d₀, (x k : ℝ) • W₀ (b₀ k)) r) ^ 2 ≤ 0 :=
          not_lt.mp hle
        have hall : ∀ r ∈ (Finset.univ : Finset (Fin m)),
            ((∑ k : Fin d₀, (x k : ℝ) • W₀ (b₀ k)) r) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg _)).mp
            (le_antisymm hle' (Finset.sum_nonneg fun r _ => sq_nonneg _))
        apply hne_vec
        ext r
        exact sq_eq_zero_iff.mp (hall r (Finset.mem_univ r))
      have hnorm_eq :
          (∑ r : Fin m, ((∑ k : Fin d₀, (x k : ℝ) • W₀ (b₀ k)) r) ^ 2) =
            (21 : ℝ) * (∑ i : Fin d₀, ∑ j : Fin d₀,
              (x i : ℝ) * (@pureGramInt (Fin d₀) _ (H₀.comap b₀) hdec_b i j : ℝ) * (x j : ℝ)) := by
        calc
          (∑ r : Fin m, ((∑ k : Fin d₀, (x k : ℝ) • W₀ (b₀ k)) r) ^ 2)
            = ∑ i : Fin d₀, ∑ j : Fin d₀,
                (x i : ℝ) * (x j : ℝ) * (∑ r : Fin m, W₀ (b₀ i) r * W₀ (b₀ j) r) := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
          _ = (21 : ℝ) * (∑ i : Fin d₀, ∑ j : Fin d₀,
                (x i : ℝ) * (@pureGramInt (Fin d₀) _ (H₀.comap b₀) hdec_b i j : ℝ) * (x j : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hij := congr_fun (congr_fun hWW (b₀ i)) (b₀ j)
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
                pureGramMatrix, Matrix.of_apply, smul_eq_mul] at hij
              have hHB : pureGramInt H₀ (b₀ i) (b₀ j) =
                  @pureGramInt (Fin d₀) _ (H₀.comap b₀) hdec_b i j := by
                unfold pureGramInt
                simp [b₀.injective.eq_iff]
              rw [hij, hHB]; ring
      rw [hnorm_eq] at hnorm_pos
      have hreal_pos : 0 < ((∑ i : Fin d₀, ∑ j : Fin d₀,
          x i * @pureGramInt (Fin d₀) _ (H₀.comap b₀) hdec_b i j * x j : Int) : ℝ) := by
        push_cast; linarith
      exact Int.cast_pos.mp hreal_pos
    obtain ⟨cIdx, hcIdx, π, hπ⟩ := @canonize_posDef_gram d₀ hd₀_pos hd₀6 (H₀.comap b₀) hdec_b hPD
    -- Reindex `b₀` by `π` so `b = π.toEmbedding.trans b₀` matches `c`.
    let b : Fin d₀ ↪ I₀ := π.toEmbedding.trans b₀
    let c := listGet (canonClasses d₀) cIdx dummyCanonClass
    have hspan : ∀ i : I₀, W₀ i ∈ Submodule.span ℝ (Set.range fun k : Fin d₀ => W₀ (b k)) := by
      intro i
      have hrange : (Set.range fun k : Fin d₀ => W₀ (b k)) =
          Set.range fun k : Fin d₀ => W₀ (b₀ k) := by
        ext v
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨π k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨π.symm k, by simp [b]⟩
      rw [hrange]
      exact hspan₀ i
    have hb_gram : ∀ k l : Fin d₀, pureGramInt H₀ (b k) (b l) = maskGram d₀ c.edgeMask k.1 l.1 := by
      intro k l
      have hHB : pureGramInt H₀ (b k) (b l) =
          @pureGramInt (Fin d₀) _ (H₀.comap b₀) hdec_b (π k) (π l) := by
        unfold pureGramInt
        simp [b, b₀.injective.eq_iff, π.injective.eq_iff]
      rw [hHB, hπ k l]
    -- Unpack `checkSingleCanonClass d₀ c = true` WITHOUT rewriting inside Boolean sub-expressions.
    have hc_ok : checkSingleCanonClass d₀ c = true :=
      list_all_mem (checkCanonDim_of_le_six hd₀_pos hd₀6)
        (listGet_lt_mem (canonClasses d₀) cIdx dummyCanonClass hcIdx)
    unfold checkSingleCanonClass at hc_ok
    obtain ⟨hc_ok1, hdisj_cond⟩ := bool_and_true hc_ok
    obtain ⟨hc_ok2, hsideB_cond⟩ := bool_and_true hc_ok1
    obtain ⟨hc_ok3, hsideA⟩ := bool_and_true hc_ok2
    obtain ⟨hc_ok4, hsize_block⟩ := bool_and_true hc_ok3
    obtain ⟨hdet_block, hinv_block⟩ := bool_and_true hc_ok4
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdet_block
    rcases hdet_block with ⟨⟨⟨hcdim, hcdet_pos⟩, _hlen_adj⟩, _hrow_len⟩
    have hinv : ∀ k l : Fin d₀,
        (∑ r : Fin d₀,
          listGet (listGet c.adjugate k.1 []) r.1 0 * pureGramInt H₀ (b r) (b l)) =
          if k = l then c.det else 0 := by
      intro k l
      have hk := list_all_range_mem hinv_block k.2
      have hkl := list_all_range_mem hk l.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hkl
      have hs1 := hkl.1
      rw [list_foldl_range_eq_sum] at hs1
      simp_rw [hb_gram]
      rw [hs1]
      by_cases h : k = l
      · subst h; simp
      · have hval : k.1 ≠ l.1 := Fin.val_ne_of_ne h
        simp [h, hval]
    have hsym_adj : ∀ k l : Fin d₀,
        listGet (listGet c.adjugate k.1 []) l.1 0 = listGet (listGet c.adjugate l.1 []) k.1 0 := by
      intro k l
      have hk := list_all_range_mem hinv_block k.2
      have hkl := list_all_range_mem hk l.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hkl
      exact hkl.2
    have hbilin := adjugate_bilin_of_row_basis H₀ W₀ hWW b hspan c hcdim hinv hsym_adj
    -- Non-basis vertices `i ∉ Finset.image b Finset.univ` map injectively into `validPairs`!
    let basisSet : Finset I₀ := Finset.univ.image b
    let nonBasisSet : Finset I₀ := Finset.univ \ basisSet
    let maskOf (i : I₀) : Nat := packBitMask fun k : Fin d₀ => decide (H₀.Adj i (b k))
    have hnonBasis_vec : ∀ i ∈ nonBasisSet, ∀ k : Nat,
        (if h : k < d₀ then pureGramInt H₀ i (b ⟨k, h⟩) else 0) =
          if k < d₀ then extVecEntry (maskOf i) k else 0 := by
      intro i hi k
      by_cases hk : k < d₀
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        have hne : i ≠ b ⟨k, hk⟩ := by
          intro heq
          rw [Finset.mem_sdiff] at hi
          exact hi.2 (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, heq.symm⟩)
        rw [extVecEntry_packBitMask (fun r : Fin d₀ => decide (H₀.Adj i (b r))) ⟨k, hk⟩]
        unfold pureGramInt
        rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
        by_cases hadj : H₀.Adj i (b ⟨k, hk⟩) <;> simp [hadj]
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
    have hquad_ext : ∀ u v : Nat → Int,
        (∀ k < d₀, u k = v k) →
        ∀ u2 v2 : Nat → Int, (∀ k < d₀, u2 k = v2 k) →
        quadBilin d₀ c.adjugate u u2 = quadBilin d₀ c.adjugate v v2 := by
      intro u v huv u2 v2 huv2
      rw [quadBilin_eq_sum, quadBilin_eq_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [huv k.1 k.2, huv2 l.1 l.2]
    have hmask_valid : ∀ i ∈ nonBasisSet,
        maskOf i < 1 <<< d₀ ∧
          quadBilin d₀ c.adjugate (extVecEntry (maskOf i)) (extVecEntry (maskOf i)) = 4 * c.det := by
      intro i hi
      refine ⟨packBitMask_lt _, ?_⟩
      have hb_ii := hbilin i i
      have hii : pureGramInt H₀ i i = 4 := by simp [pureGramInt]
      rw [hii] at hb_ii
      have hq := hquad_ext
        (fun k => if h : k < d₀ then pureGramInt H₀ i (b ⟨k, h⟩) else 0)
        (extVecEntry (maskOf i))
        (fun k hk => by rw [hnonBasis_vec i hi k]; simp [hk])
        (fun k => if h : k < d₀ then pureGramInt H₀ i (b ⟨k, h⟩) else 0)
        (extVecEntry (maskOf i))
        (fun k hk => by rw [hnonBasis_vec i hi k]; simp [hk])
      linarith
    have hmask_inj : Set.InjOn maskOf nonBasisSet := by
      intro i1 hi1 i2 hi2 hsame
      by_contra hne
      have hb12 := hbilin i1 i2
      have hq12 := hquad_ext
        (fun k => if h : k < d₀ then pureGramInt H₀ i1 (b ⟨k, h⟩) else 0)
        (extVecEntry (maskOf i1))
        (fun k hk => by rw [hnonBasis_vec i1 hi1 k]; simp [hk])
        (fun k => if h : k < d₀ then pureGramInt H₀ i2 (b ⟨k, h⟩) else 0)
        (extVecEntry (maskOf i2))
        (fun k hk => by rw [hnonBasis_vec i2 hi2 k]; simp [hk])
      rw [hq12, hsame, (hmask_valid i2 hi2).2] at hb12
      unfold pureGramInt at hb12
      simp only [hne, ↓reduceIte] at hb12
      by_cases hadj : H₀.Adj i1 i2 <;> simp [hadj] at hb12 <;> omega
    -- Part 1: When `d ≤ 5`, `Fintype.card I₀ ≤ 15`.
    have hpart1 : d ≤ 5 → Fintype.card I₀ ≤ 15 := by
      intro hd5
      have hd₀5 : d₀ ≤ 5 := by omega
      let validPairs := (List.range (1 <<< d₀)).filterMap fun vm =>
        let mv := matVecList d₀ c.adjugate (extVecEntry vm)
        if dotVecList 0 (extVecEntry vm) mv == 4 * c.det then some (vm, mv) else none
      have hsize_le : d₀ + validPairs.length ≤ 15 := by
        have hs := decide_eq_true_eq.mp hsize_block
        simpa only [hd₀5, ↓reduceIte] using hs
      let validFinset : Finset Nat := (validPairs.map Prod.fst).toFinset
      have himg_sub : nonBasisSet.image maskOf ⊆ validFinset := by
        intro vm hvm
        rcases Finset.mem_image.mp hvm with ⟨i, hi, rfl⟩
        obtain ⟨hlt, hq⟩ := hmask_valid i hi
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨(maskOf i, matVecList d₀ c.adjugate (extVecEntry (maskOf i))), ?_, rfl⟩
        rw [List.mem_filterMap]
        refine ⟨maskOf i, List.mem_range.mpr hlt, ?_⟩
        change (if quadBilin d₀ c.adjugate (extVecEntry (maskOf i)) (extVecEntry (maskOf i)) ==
          4 * c.det then _ else _) = _
        simp [hq]
      have hcard_nb : nonBasisSet.card ≤ validPairs.length := by
        have h1 : nonBasisSet.card = (nonBasisSet.image maskOf).card :=
          (Finset.card_image_of_injOn hmask_inj).symm
        have h2 : (nonBasisSet.image maskOf).card ≤ validFinset.card :=
          Finset.card_le_card himg_sub
        have h3 : validFinset.card ≤ (validPairs.map Prod.fst).length := List.toFinset_card_le _
        rw [List.length_map] at h3
        omega
      have hcard_b : basisSet.card = d₀ := by
        simp [basisSet, Finset.card_image_of_injective, b.injective]
      have hpart_univ : Fintype.card I₀ = nonBasisSet.card + basisSet.card := by
        have hsub : basisSet ⊆ Finset.univ := Finset.subset_univ _
        have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
        simpa [nonBasisSet] using hsdiff.symm
      omega
    -- Part 2: Induced-subgraph embedding `I₀ ↪ Fin 27` for all `d ≤ 6`!
    refine ⟨hpart1, ?_⟩
    -- Choose Side A if all `i ∈ nonBasisSet` have `listGet c.mMapA (maskOf i) (-1) ≥ 0`, else Side B.
    let useSideA : Prop := ∀ i ∈ nonBasisSet, 0 ≤ listGet c.mMapA (maskOf i) (-1)
    let validPairs := (List.range (1 <<< d₀)).filterMap fun vm =>
      let mv := matVecList d₀ c.adjugate (extVecEntry vm)
      if dotVecList 0 (extVecEntry vm) mv == 4 * c.det then some (vm, mv) else none
    have hmem_vp : ∀ i ∈ nonBasisSet,
        (maskOf i, matVecList d₀ c.adjugate (extVecEntry (maskOf i))) ∈ validPairs := by
      intro i hi
      obtain ⟨hlt, hq⟩ := hmask_valid i hi
      rw [List.mem_filterMap]
      refine ⟨maskOf i, List.mem_range.mpr hlt, ?_⟩
      change (if quadBilin d₀ c.adjugate (extVecEntry (maskOf i)) (extVecEntry (maskOf i)) ==
        4 * c.det then _ else _) = _
      simp [hq]
    -- Helper proving embedding from ANY `(bMap, mMap)` that passes `checkSide` and covers `nonBasisSet`!
    have hembed_from_side : ∀ (bMap : List Nat) (mMap : List Int),
        (bMap.length == d₀ && mMap.length == (1 <<< d₀) &&
          (List.range d₀).all (fun i => decide (listGet bMap i 27 < 27)) &&
          (List.range d₀).all (fun i => (List.range d₀).all fun j =>
            if i ≥ j then true
            else
              let u := listGet bMap i 0
              let v := listGet bMap j 0
              (u != v) && (cubicAdjNat u v == maskAdj d₀ c.edgeMask i j)) &&
          validPairs.all (fun (vm, w1) =>
            let mv := listGet mMap vm (-1)
            if mv < 0 then true
            else
              let u := mv.toNat
              decide (u < 27) &&
              (List.range d₀).all (fun i =>
                let v := listGet bMap i 0
                (u != v) && (cubicAdjNat u v == (((vm >>> i) &&& 1) == 1))) &&
              validPairs.all fun (vm2, _) =>
                if vm ≥ vm2 then true
                else
                  let mv2 := listGet mMap vm2 (-1)
                  if mv2 < 0 then true
                  else
                    let v2 := mv2.toNat
                    let ip := dotVecList 0 (extVecEntry vm2) w1
                    (u != v2) &&
                    ((ip == -2 * c.det && cubicAdjNat u v2) ||
                     (ip == c.det && !cubicAdjNat u v2)))) = true →
        (∀ i ∈ nonBasisSet, 0 ≤ listGet mMap (maskOf i) (-1)) →
        ∃ f : I₀ ↪ Fin 27, ∀ i j : I₀, H₀.Adj i j ↔ cubicSurfaceLinesGraph.Adj (f i) (f j) := by
      intro bMap mMap hside hcov
      simp only [Bool.and_eq_true, beq_iff_eq] at hside
      rcases hside with ⟨⟨⟨⟨hbLen, hmLen⟩, hbLt⟩, hbAdj⟩, hmValid⟩
      have hb_lt27 : ∀ k : Fin d₀, listGet bMap k.1 0 < 27 := by
        intro k
        have hk := decide_eq_true_eq.mp (list_all_range_mem hbLt k.2)
        have hget_eq : ∀ (l : List Nat) (idx : Nat), idx < l.length →
            listGet l idx 0 = listGet l idx 27 := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons a as ihl =>
              intro idx h
              cases idx with
              | zero => rfl
              | succ m => exact ihl m (by simp at h; omega)
        rw [hget_eq bMap k.1 (by omega)]
        exact hk
      have hm_lt27 : ∀ i ∈ nonBasisSet, (listGet mMap (maskOf i) (-1)).toNat < 27 := by
        intro i hi
        have hvp := list_all_mem hmValid (hmem_vp i hi)
        have hnonneg := hcov i hi
        have hnotlt : ¬ (listGet mMap (maskOf i) (-1) < 0) := not_lt.mpr hnonneg
        simp only [hnotlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hvp
        exact hvp.1.1
      -- Define `fFun i : Fin 27` by cases on `i ∈ basisSet`!
      have hbasis_dec : ∀ i : I₀, (∃ k : Fin d₀, b k = i) ∨ i ∈ nonBasisSet := by
        intro i
        by_cases h : i ∈ basisSet
        · obtain ⟨k, _, hki⟩ := Finset.mem_image.mp h
          exact Or.inl ⟨k, hki⟩
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
      let fFun (i : I₀) : Fin 27 :=
        if h : ∃ k : Fin d₀, b k = i then
          ⟨listGet bMap (Classical.choose h).1 0, hb_lt27 (Classical.choose h)⟩
        else
          have hnb : i ∈ nonBasisSet := (hbasis_dec i).resolve_left h
          ⟨(listGet mMap (maskOf i) (-1)).toNat, hm_lt27 i hnb⟩
      -- Prove simultaneously for `i ≠ j`: `fFun i ≠ fFun j ∧ (H₀.Adj i j ↔ Adj (fFun i) (fFun j))`!
      have hmain : ∀ i j : I₀, i ≠ j →
          fFun i ≠ fFun j ∧ (H₀.Adj i j ↔ cubicSurfaceLinesGraph.Adj (fFun i) (fFun j)) := by
        have hbb : ∀ k1 k2 : Fin d₀, k1 ≠ k2 →
            let u : Fin 27 := ⟨listGet bMap k1.1 0, hb_lt27 k1⟩
            let v : Fin 27 := ⟨listGet bMap k2.1 0, hb_lt27 k2⟩
            u ≠ v ∧ (H₀.Adj (b k1) (b k2) ↔ cubicSurfaceLinesGraph.Adj u v) := by
          intro k1 k2 hkne
          have hwlog : ∀ a1 a2 : Fin d₀, a1.1 < a2.1 →
              let u : Fin 27 := ⟨listGet bMap a1.1 0, hb_lt27 a1⟩
              let v : Fin 27 := ⟨listGet bMap a2.1 0, hb_lt27 a2⟩
              u ≠ v ∧ (H₀.Adj (b a1) (b a2) ↔ cubicSurfaceLinesGraph.Adj u v) := by
            intro a1 a2 hlt
            have h1 := list_all_range_mem (list_all_range_mem hbAdj a1.2) a2.2
            have hnotge : ¬ (a1.1 ≥ a2.1) := by omega
            simp only [hnotge, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
            refine ⟨fun heq => h1.1 (congr_arg Fin.val heq), ?_⟩
            have hbg := hb_gram a1 a2
            unfold pureGramInt maskGram at hbg
            have hne_a : b a1 ≠ b a2 := fun h => (ne_of_lt hlt) (congr_arg Fin.val (b.injective h))
            have hne_v : (a1.1 == a2.1) = false := beq_false_of_ne (ne_of_lt hlt)
            rw [ite_eq_right_iff.mpr fun h => (hne_a h).elim, hne_v] at hbg
            change H₀.Adj (b a1) (b a2) ↔ cubicAdjNat (listGet bMap a1.1 0) (listGet bMap a2.1 0) = true
            rw [h1.2]
            by_cases hadj : H₀.Adj (b a1) (b a2) <;>
              cases hm : maskAdj d₀ c.edgeMask a1.1 a2.1 <;> simp [hadj, hm] at hbg ⊢
          rcases lt_trichotomy k1.1 k2.1 with hlt | heq | hgt
          · exact hwlog k1 k2 hlt
          · exact (hkne (Fin.ext heq)).elim
          · obtain ⟨hne_uv, hadj_uv⟩ := hwlog k2 k1 hgt
            refine ⟨Ne.symm hne_uv, ?_⟩
            rw [H₀.adj_comm, cubicSurfaceLinesGraph.adj_comm]
            exact hadj_uv
        have hmb : ∀ (i : I₀) (hi : i ∈ nonBasisSet) (k : Fin d₀),
            let u : Fin 27 := ⟨(listGet mMap (maskOf i) (-1)).toNat, hm_lt27 i hi⟩
            let v : Fin 27 := ⟨listGet bMap k.1 0, hb_lt27 k⟩
            u ≠ v ∧ (H₀.Adj i (b k) ↔ cubicSurfaceLinesGraph.Adj u v) := by
          intro i hi k
          have hvp := list_all_mem hmValid (hmem_vp i hi)
          have hnotlt : ¬ (listGet mMap (maskOf i) (-1) < 0) := not_lt.mpr (hcov i hi)
          simp only [hnotlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hvp
          have hbk := list_all_range_mem hvp.1.2 k.2
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hbk
          refine ⟨fun heq => hbk.1 (congr_arg Fin.val heq), ?_⟩
          change H₀.Adj i (b k) ↔
            cubicAdjNat (listGet mMap (maskOf i) (-1)).toNat (listGet bMap k.1 0) = true
          rw [hbk.2]
          have htb := packBitMask_testBit (fun r : Fin d₀ => decide (H₀.Adj i (b r))) k
          change H₀.Adj i (b k) ↔ (((maskOf i >>> k.1) &&& 1) == 1) = true
          rw [htb, decide_eq_true_iff]
        have hmm : ∀ (i1 : I₀) (hi1 : i1 ∈ nonBasisSet) (i2 : I₀) (hi2 : i2 ∈ nonBasisSet),
            i1 ≠ i2 →
            let u1 : Fin 27 := ⟨(listGet mMap (maskOf i1) (-1)).toNat, hm_lt27 i1 hi1⟩
            let u2 : Fin 27 := ⟨(listGet mMap (maskOf i2) (-1)).toNat, hm_lt27 i2 hi2⟩
            u1 ≠ u2 ∧ (H₀.Adj i1 i2 ↔ cubicSurfaceLinesGraph.Adj u1 u2) := by
          have hwlog_mm : ∀ (a1 : I₀) (ha1 : a1 ∈ nonBasisSet) (a2 : I₀) (ha2 : a2 ∈ nonBasisSet),
              a1 ≠ a2 → maskOf a1 < maskOf a2 →
              let u1 : Fin 27 := ⟨(listGet mMap (maskOf a1) (-1)).toNat, hm_lt27 a1 ha1⟩
              let u2 : Fin 27 := ⟨(listGet mMap (maskOf a2) (-1)).toNat, hm_lt27 a2 ha2⟩
              u1 ≠ u2 ∧ (H₀.Adj a1 a2 ↔ cubicSurfaceLinesGraph.Adj u1 u2) := by
            intro a1 ha1 a2 ha2 hne12 hlt_m
            have hvp1 := list_all_mem hmValid (hmem_vp a1 ha1)
            have hnotlt1 : ¬ (listGet mMap (maskOf a1) (-1) < 0) := not_lt.mpr (hcov a1 ha1)
            simp only [hnotlt1, ↓reduceIte, Bool.and_eq_true] at hvp1
            have hvp2 := list_all_mem hvp1.2 (hmem_vp a2 ha2)
            have hnotge : ¬ (maskOf a1 ≥ maskOf a2) := by omega
            have hnotlt2 : ¬ (listGet mMap (maskOf a2) (-1) < 0) := not_lt.mpr (hcov a2 ha2)
            simp only [hnotge, hnotlt2, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hvp2
            refine ⟨fun heq => hvp2.1 (congr_arg Fin.val heq), ?_⟩
            -- Relate `dotVecList 0 (extVecEntry (maskOf a2)) (matVecList ... (maskOf a1))` to `c.det * pureGramInt H₀ a1 a2`!
            have hip_eq : dotVecList 0 (extVecEntry (maskOf a2))
                (matVecList d₀ c.adjugate (extVecEntry (maskOf a1))) =
                c.det * pureGramInt H₀ a1 a2 := by
              change quadBilin d₀ c.adjugate (extVecEntry (maskOf a2)) (extVecEntry (maskOf a1)) = _
              have hsym_q : quadBilin d₀ c.adjugate (extVecEntry (maskOf a2))
                  (extVecEntry (maskOf a1)) =
                  quadBilin d₀ c.adjugate (extVecEntry (maskOf a1)) (extVecEntry (maskOf a2)) := by
                rw [quadBilin_eq_sum, quadBilin_eq_sum, Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                rw [hsym_adj l k]; ring
              rw [hsym_q, hbilin a1 a2]
              exact (hquad_ext _ _ (fun k hk => by rw [hnonBasis_vec a1 ha1 k]; simp [hk])
                _ _ (fun k hk => by rw [hnonBasis_vec a2 ha2 k]; simp [hk])).symm
            rw [hip_eq] at hvp2
            unfold pureGramInt at hvp2
            simp only [hne12, ↓reduceIte] at hvp2
            change H₀.Adj a1 a2 ↔
              cubicAdjNat (listGet mMap (maskOf a1) (-1)).toNat
                (listGet mMap (maskOf a2) (-1)).toNat = true
            rcases hvp2.2 with ⟨hip, hadj_c⟩ | ⟨hip, hnon_c⟩
            · rw [hadj_c]; simp
              by_cases h : H₀.Adj a1 a2
              · exact h
              · simp [h] at hip; omega
            · rw [hnon_c]; simp
              intro h
              simp [h] at hip; omega
          intro i1 hi1 i2 hi2 hne12
          have hne_m : maskOf i1 ≠ maskOf i2 := fun h => hne12 (hmask_inj hi1 hi2 h)
          rcases lt_trichotomy (maskOf i1) (maskOf i2) with hlt | heq | hgt
          · exact hwlog_mm i1 hi1 i2 hi2 hne12 hlt
          · exact (hne_m heq).elim
          · obtain ⟨hne_u, hadj_u⟩ := hwlog_mm i2 hi2 i1 hi1 (Ne.symm hne12) hgt
            refine ⟨Ne.symm hne_u, ?_⟩
            rw [H₀.adj_comm, cubicSurfaceLinesGraph.adj_comm]
            exact hadj_u
        intro i j hij
        by_cases hi_b : ∃ k : Fin d₀, b k = i <;> by_cases hj_b : ∃ k : Fin d₀, b k = j
        · have hk1 := Classical.choose_spec hi_b
          have hk2 := Classical.choose_spec hj_b
          have hkne : Classical.choose hi_b ≠ Classical.choose hj_b := by
            intro h; apply hij; rw [← hk1, ← hk2, h]
          simp only [fFun, hi_b, hj_b, ↓reduceDIte]
          have hres := hbb (Classical.choose hi_b) (Classical.choose hj_b) hkne
          rwa [hk1, hk2] at hres
        · have hk1 := Classical.choose_spec hi_b
          have hj_nb : j ∈ nonBasisSet := (hbasis_dec j).resolve_left hj_b
          simp only [fFun, hi_b, hj_b, ↓reduceDIte]
          obtain ⟨hne_u, hadj_u⟩ := hmb j hj_nb (Classical.choose hi_b)
          rw [hk1] at hadj_u
          refine ⟨Ne.symm hne_u, ?_⟩
          rw [H₀.adj_comm, cubicSurfaceLinesGraph.adj_comm]
          exact hadj_u
        · have hi_nb : i ∈ nonBasisSet := (hbasis_dec i).resolve_left hi_b
          have hk2 := Classical.choose_spec hj_b
          simp only [fFun, hi_b, hj_b, ↓reduceDIte]
          obtain ⟨hne_u, hadj_u⟩ := hmb i hi_nb (Classical.choose hj_b)
          rw [hk2] at hadj_u
          exact ⟨hne_u, hadj_u⟩
        · have hi_nb : i ∈ nonBasisSet := (hbasis_dec i).resolve_left hi_b
          have hj_nb : j ∈ nonBasisSet := (hbasis_dec j).resolve_left hj_b
          simp only [fFun, hi_b, hj_b, ↓reduceDIte]
          exact hmm i hi_nb j hj_nb hij
      refine ⟨⟨fFun, fun i j heq => by_contra fun hij => (hmain i j hij).1 heq⟩, ?_⟩
      intro i j
      by_cases hij : i = j
      · subst hij; simp [SimpleGraph.irrefl]
      · exact (hmain i j hij).2
    -- Apply `hembed_from_side` to Side A or Side B!
    by_cases hA : ∀ i ∈ nonBasisSet, 0 ≤ listGet c.mMapA (maskOf i) (-1)
    · exact hembed_from_side c.bMapA c.mMapA hsideA hA
    · push Not at hA
      rcases hA with ⟨i₀, hi₀, hi₀_neg⟩
      -- Notice `sameSide` cannot be `true` when `listGet c.mMapA (maskOf i₀) (-1) < 0`!
      have hsame_false : (c.bMapA == c.bMapB && c.mMapA == c.mMapB) = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        simp only [htrue, ↓reduceIte] at hdisj_cond
        have hv0 := list_all_mem hdisj_cond (hmem_vp i₀ hi₀)
        simp only [decide_eq_true_eq] at hv0
        omega
      simp only [hsame_false, Bool.false_eq_true, ↓reduceIte] at hsideB_cond hdisj_cond
      have hB : ∀ i ∈ nonBasisSet, 0 ≤ listGet c.mMapB (maskOf i) (-1) := by
        intro i hi
        have hd0 := list_all_mem hdisj_cond (hmem_vp i₀ hi₀)
        have hnotge : ¬ (listGet c.mMapA (maskOf i₀) (-1) ≥ 0) := not_le.mpr hi₀_neg
        simp only [hnotge, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hd0
        by_cases hii0 : i = i₀
        · subst hii0; exact hd0.1
        · have hd_i := list_all_mem hd0.2 (hmem_vp i hi)
          have hip_eq : dotVecList 0 (extVecEntry (maskOf i))
              (matVecList d₀ c.adjugate (extVecEntry (maskOf i₀))) =
              c.det * pureGramInt H₀ i₀ i := by
            change quadBilin d₀ c.adjugate (extVecEntry (maskOf i)) (extVecEntry (maskOf i₀)) = _
            have hsym_q : quadBilin d₀ c.adjugate (extVecEntry (maskOf i))
                (extVecEntry (maskOf i₀)) =
                quadBilin d₀ c.adjugate (extVecEntry (maskOf i₀)) (extVecEntry (maskOf i)) := by
              rw [quadBilin_eq_sum, quadBilin_eq_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hsym_adj l k]; ring
            rw [hsym_q, hbilin i₀ i]
            exact (hquad_ext _ _ (fun k hk => by rw [hnonBasis_vec i₀ hi₀ k]; simp [hk])
              _ _ (fun k hk => by rw [hnonBasis_vec i hi k]; simp [hk])).symm
          have hcond : (dotVecList 0 (extVecEntry (maskOf i))
              (matVecList d₀ c.adjugate (extVecEntry (maskOf i₀))) == c.det ||
            dotVecList 0 (extVecEntry (maskOf i))
              (matVecList d₀ c.adjugate (extVecEntry (maskOf i₀))) == -2 * c.det) = true := by
            rw [hip_eq]
            unfold pureGramInt
            rw [ite_eq_right_iff.mpr fun h => (Ne.symm hii0 h).elim]
            by_cases hadj : H₀.Adj i₀ i
            · rw [Bool.or_eq_true]
              right
              rw [beq_iff_eq]
              simp only [hadj, ↓reduceIte]
              ring
            · rw [Bool.or_eq_true]
              left
              rw [beq_iff_eq]
              simp only [hadj, ↓reduceIte]
              ring
          simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hd_i
          exact hd_i
      exact hembed_from_side c.bMapB c.mMapB hsideB_cond hB

/-- Rank-`≤ 5` pure-triangle graphs have at most `15` vertices. -/
theorem pure_gram_card_le_fifteen_of_rank_le_five {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    {m : Nat} (W₀ : Matrix I₀ (Fin m) ℝ) (U : Submodule ℝ (Fin m → ℝ))
    (hrows : ∀ i : I₀, W₀ i ∈ U) (hdim : Module.finrank ℝ U ≤ 5)
    (hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀) :
    Fintype.card I₀ ≤ 15 :=
  (pure_gram_embeds_and_bounds H₀ (by norm_num : 5 ≤ 6) W₀ U hrows hdim hWW).1 (le_refl 5)

/-- Every rank-`≤ 6` pure-triangle graph embeds as an induced subgraph into the `27`-line
cubic-surface graph `srg(27, 10, 1, 5)`. -/
theorem pure_gram_embeds_in_cubicSurface {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    {m : Nat} (W₀ : Matrix I₀ (Fin m) ℝ) (U : Submodule ℝ (Fin m → ℝ))
    (hrows : ∀ i : I₀, W₀ i ∈ U) (hdim : Module.finrank ℝ U ≤ 6)
    (hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀) :
    ∃ f : I₀ ↪ Fin 27, ∀ i j : I₀, H₀.Adj i j ↔ cubicSurfaceLinesGraph.Adj (f i) (f j) :=
  (pure_gram_embeds_and_bounds H₀ (le_refl 6) W₀ U hrows hdim hWW).2

/-- Every rank-`≤ 6` pure-triangle graph has at most `27` vertices. -/
theorem pure_gram_card_le_twenty_seven_of_rank_le_six {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    {m : Nat} (W₀ : Matrix I₀ (Fin m) ℝ) (U : Submodule ℝ (Fin m → ℝ))
    (hrows : ∀ i : I₀, W₀ i ∈ U) (hdim : Module.finrank ℝ U ≤ 6)
    (hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀) :
    Fintype.card I₀ ≤ 27 := by
  obtain ⟨f, _⟩ := pure_gram_embeds_in_cubicSurface H₀ W₀ U hrows hdim hWW
  simpa using Fintype.card_le_of_injective f f.injective

end TruthMines.ConwayNinetyNineGraph
