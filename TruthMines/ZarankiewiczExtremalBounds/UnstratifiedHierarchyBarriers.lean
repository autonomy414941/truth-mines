import TruthMines.ZarankiewiczExtremalBounds.LowerBandUpperRecords
import TruthMines.ZarankiewiczExtremalBounds.UpperBandUpperRecords

set_option autoImplicit false

/-!
# Unstratified Coupled Neighborhood-Load LP Hierarchy Barriers

Formalizes the unstratified degree-histogram and coupled two-sided neighborhood-load
relaxation `UnstratifiedCoupledFlow n T K`, proves that every rectangle-free `n × n` binary
matrix of weight `T` induces a valid solution at `K = n + 1`, and exhibits explicit
non-negative integer solutions at `(33, 201)`, `(34, 210)`, `(35, 220)`, `(36, 230)`,
`(37, 239)`, and `(38, 247)`—strictly above our certified upper bounds `199, 208, 216, 225,
235, 246`. This proves that unstratified degree-and-neighborhood LP methods cannot establish
any of the six new Zarankiewicz upper-bound records.
-/

namespace TruthMines.ZarankiewiczExtremalBounds

open Finset

/-- Non-negative integer degree-histogram and degree-incidence flow data `(nr, nc, flow)`
for the unstratified coupled neighborhood-load relaxation at order `n`, weight `T`, and
degree horizon `K`. -/
structure UnstratifiedFlowWitness where
  nr   : List ℕ
  nc   : List ℕ
  flow : List (List ℕ)

def listGetRow : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listGetRow rs k

def flowEntry (w : UnstratifiedFlowWitness) (i j : ℕ) : ℕ :=
  listGetNat (listGetRow w.flow i) j

/-- Propositional specification of the unstratified pair-capacity, flow-conservation, and
two-sided neighborhood-load relaxation over `range K`. -/
def IsValidUnstratifiedFlow (n T K : ℕ) (w : UnstratifiedFlowWitness) : Prop :=
  (∑ i ∈ range K, listGetNat w.nr i = n) ∧
  (∑ j ∈ range K, listGetNat w.nc j = n) ∧
  (∑ i ∈ range K, i * listGetNat w.nr i = T) ∧
  (∑ j ∈ range K, j * listGetNat w.nc j = T) ∧
  (∑ i ∈ range K, i * (i - 1) * listGetNat w.nr i ≤ n * (n - 1)) ∧
  (∑ j ∈ range K, j * (j - 1) * listGetNat w.nc j ≤ n * (n - 1)) ∧
  (∀ i ∈ range K, ∑ j ∈ range K, flowEntry w i j = i * listGetNat w.nr i) ∧
  (∀ j ∈ range K, ∑ i ∈ range K, flowEntry w i j = j * listGetNat w.nc j) ∧
  (∀ i ∈ range K, ∑ j ∈ range K, j * flowEntry w i j ≤ ((n - 1) + i) * listGetNat w.nr i) ∧
  (∀ j ∈ range K, ∑ i ∈ range K, i * flowEntry w i j ≤ ((n - 1) + j) * listGetNat w.nc j)

theorem listGetNat_map_range {f : ℕ → ℕ} : ∀ (K i : ℕ), i < K →
    listGetNat ((List.range K).map f) i = f i
  | 0, _, hi => by omega
  | K + 1, i, hi => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hlen : ((List.range K).map f).length = K := by simp
      have happend : ∀ (xs ys : List ℕ) (idx : ℕ),
          listGetNat (xs ++ ys) idx =
            if idx < xs.length then listGetNat xs idx else listGetNat ys (idx - xs.length) := by
        intro xs ys idx
        induction xs generalizing idx with
        | nil => simp
        | cons x xs ih =>
            cases idx with
            | zero => simp [listGetNat]
            | succ idx' =>
                simp only [List.cons_append, listGetNat, List.length_cons]
                rw [ih idx']
                by_cases hlt : idx' < xs.length
                · have hlt' : idx' + 1 < xs.length + 1 := by omega
                  simp [hlt, hlt']
                · have hlt' : ¬(idx' + 1 < xs.length + 1) := by omega
                  have hsub : idx' + 1 - (xs.length + 1) = idx' - xs.length := by omega
                  simp [hlt, hlt', hsub]
      rw [happend, hlen]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · simp [hlt, listGetNat_map_range K i hlt]
      · simp [listGetNat]

theorem listGetRow_map_range {f : ℕ → List ℕ} : ∀ (K i : ℕ), i < K →
    listGetRow ((List.range K).map f) i = f i
  | 0, _, hi => by omega
  | K + 1, i, hi => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hlen : ((List.range K).map f).length = K := by simp
      have happend : ∀ (xs ys : List (List ℕ)) (idx : ℕ),
          listGetRow (xs ++ ys) idx =
            if idx < xs.length then listGetRow xs idx else listGetRow ys (idx - xs.length) := by
        intro xs ys idx
        induction xs generalizing idx with
        | nil => simp
        | cons x xs ih =>
            cases idx with
            | zero => simp [listGetRow]
            | succ idx' =>
                simp only [List.cons_append, listGetRow, List.length_cons]
                rw [ih idx']
                by_cases hlt : idx' < xs.length
                · have hlt' : idx' + 1 < xs.length + 1 := by omega
                  simp [hlt, hlt']
                · have hlt' : ¬(idx' + 1 < xs.length + 1) := by omega
                  have hsub : idx' + 1 - (xs.length + 1) = idx' - xs.length := by omega
                  simp [hlt, hlt', hsub]
      rw [happend, hlen]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · simp [hlt, listGetRow_map_range K i hlt]
      · simp [listGetRow]

/-- **Relaxation Soundness**: every rectangle-free `n × n` binary matrix `M` of weight `T`
(with all row and column degrees `< K`, in particular for `K = n + 1`) induces a valid
`UnstratifiedFlowWitness` satisfying `IsValidUnstratifiedFlow n T K`. -/
theorem rectangleFree_induces_unstratifiedFlow {n T K : ℕ} {M : BinaryMatrix n}
    (hM : RectangleFree M) (hT : totalOnes M = T)
    (hKr : ∀ r : Fin n, rowDeg M r < K) (hKc : ∀ c : Fin n, colDeg M c < K) :
    ∃ w : UnstratifiedFlowWitness, IsValidUnstratifiedFlow n T K w := by
  let w : UnstratifiedFlowWitness :=
    { nr := (List.range K).map (rowCount M)
      nc := (List.range K).map (colCount M)
      flow := (List.range K).map (fun i => (List.range K).map (fun j => degIncidence M i j)) }
  have hnr : ∀ i ∈ range K, listGetNat w.nr i = rowCount M i := fun i hi =>
    listGetNat_map_range K i (mem_range.mp hi)
  have hnc : ∀ j ∈ range K, listGetNat w.nc j = colCount M j := fun j hj =>
    listGetNat_map_range K j (mem_range.mp hj)
  have hfl : ∀ i ∈ range K, ∀ j ∈ range K, flowEntry w i j = degIncidence M i j := by
    intro i hi j hj
    unfold flowEntry
    rw [listGetRow_map_range K i (mem_range.mp hi), listGetNat_map_range K j (mem_range.mp hj)]
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_congr rfl (fun i hi => hnr i hi)]
    exact sum_colCount_eq (transposeMatrix M) K hKr
  · rw [sum_congr rfl (fun j hj => hnc j hj)]
    exact sum_colCount_eq M K hKc
  · rw [sum_congr rfl (fun i hi => by rw [hnr i hi]), sum_mul_rowCount_eq_totalOnes M K hKr, hT]
  · rw [sum_congr rfl (fun j hj => by rw [hnc j hj]), sum_mul_colCount_eq_totalOnes M K hKc, hT]
  · rw [sum_congr rfl (fun i hi => by rw [hnr i hi])]
    exact sum_pair_rowCount_le hM K hKr
  · rw [sum_congr rfl (fun j hj => by rw [hnc j hj])]
    exact sum_pair_colCount_le hM K hKc
  · intro i hi
    rw [sum_congr rfl (fun j hj => hfl i hi j hj), hnr i hi]
    exact sum_degIncidence_row M K hKc i
  · intro j hj
    rw [sum_congr rfl (fun i hi => hfl i hi j hj), hnc j hj]
    exact sum_degIncidence_col M K hKr j
  · intro i hi
    rw [sum_congr rfl (fun j hj => by rw [hfl i hi j hj]), hnr i hi]
    exact sum_nbhd_degIncidence_row_le hM K hKc i
  · intro j hj
    rw [sum_congr rfl (fun i hi => by rw [hfl i hi j hj]), hnc j hj]
    exact sum_nbhd_degIncidence_col_le hM K hKr j

/-- Computable kernel checker for `IsValidUnstratifiedFlow n T K w`. -/
def checkUnstratifiedFlow (n T K : ℕ) (w : UnstratifiedFlowWitness) : Bool :=
  let ks := List.range K
  decide (∑ i ∈ range K, listGetNat w.nr i = n) &&
  decide (∑ j ∈ range K, listGetNat w.nc j = n) &&
  decide (∑ i ∈ range K, i * listGetNat w.nr i = T) &&
  decide (∑ j ∈ range K, j * listGetNat w.nc j = T) &&
  decide (∑ i ∈ range K, i * (i - 1) * listGetNat w.nr i ≤ n * (n - 1)) &&
  decide (∑ j ∈ range K, j * (j - 1) * listGetNat w.nc j ≤ n * (n - 1)) &&
  ks.all (fun i => decide (∑ j ∈ range K, flowEntry w i j = i * listGetNat w.nr i)) &&
  ks.all (fun j => decide (∑ i ∈ range K, flowEntry w i j = j * listGetNat w.nc j)) &&
  ks.all (fun i => decide (∑ j ∈ range K, j * flowEntry w i j ≤ ((n - 1) + i) * listGetNat w.nr i)) &&
  ks.all (fun j => decide (∑ i ∈ range K, i * flowEntry w i j ≤ ((n - 1) + j) * listGetNat w.nc j))

theorem isValidUnstratifiedFlow_of_check {n T K : ℕ} {w : UnstratifiedFlowWitness}
    (h : checkUnstratifiedFlow n T K w = true) : IsValidUnstratifiedFlow n T K w := by
  unfold checkUnstratifiedFlow at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact h7 i (mem_range.mp hi)
  · intro j hj; exact h8 j (mem_range.mp hj)
  · intro i hi; exact h9 i (mem_range.mp hi)
  · intro j hj; exact h10 j (mem_range.mp hj)

/-- Explicit integer solution to the unstratified coupled neighborhood-load system at `(n = 33, T = 201)`. -/
def unstratifiedWitnessThirtyThree : UnstratifiedFlowWitness :=
  { nr := [0, 0, 0, 0, 1, 5, 18, 8, 1, 0, 0, 0, 0, 0, 0], nc := [0, 0, 0, 0, 0, 7, 17, 8, 1, 0, 0, 0, 0, 0, 0], flow := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 16, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 70, 36, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 24, 32, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ] }

theorem unstratified_barrier_thirtyThree :
    IsValidUnstratifiedFlow 33 201 15 unstratifiedWitnessThirtyThree ∧
      ¬∃ M : BinaryMatrix 33, RectangleFree M ∧ totalOnes M = 201 := by
  refine ⟨isValidUnstratifiedFlow_of_check rfl, ?_⟩
  rintro ⟨M, hM, hT⟩
  have hub := zarankiewicz_thirtyThree_upper_record M hM
  omega

/-- Explicit integer solution to the unstratified coupled neighborhood-load system at `(n = 34, T = 210)`. -/
def unstratifiedWitnessThirtyFour : UnstratifiedFlowWitness :=
  { nr := [0, 0, 0, 0, 0, 9, 13, 9, 3, 0, 0, 0, 0, 0, 0], nc := [0, 0, 0, 0, 0, 9, 13, 9, 3, 0, 0, 0, 0, 0, 0], flow := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 21, 23, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 39, 39, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 21, 39, 3, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 23, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ] }

theorem unstratified_barrier_thirtyFour :
    IsValidUnstratifiedFlow 34 210 15 unstratifiedWitnessThirtyFour ∧
      ¬∃ M : BinaryMatrix 34, RectangleFree M ∧ totalOnes M = 210 := by
  refine ⟨isValidUnstratifiedFlow_of_check rfl, ?_⟩
  rintro ⟨M, hM, hT⟩
  have hub := zarankiewicz_thirtyFour_upper_record M hM
  omega

/-- Explicit integer solution to the unstratified coupled neighborhood-load system at `(n = 35, T = 220)`. -/
def unstratifiedWitnessThirtyFive : UnstratifiedFlowWitness :=
  { nr := [0, 0, 0, 0, 0, 3, 19, 13, 0, 0, 0, 0, 0, 0, 0], nc := [0, 0, 0, 0, 0, 3, 19, 13, 0, 0, 0, 0, 0, 0, 0], flow := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 13, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 34, 78, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 13, 78, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ] }

theorem unstratified_barrier_thirtyFive :
    IsValidUnstratifiedFlow 35 220 15 unstratifiedWitnessThirtyFive ∧
      ¬∃ M : BinaryMatrix 35, RectangleFree M ∧ totalOnes M = 220 := by
  refine ⟨isValidUnstratifiedFlow_of_check rfl, ?_⟩
  rintro ⟨M, hM, hT⟩
  have hub := zarankiewicz_thirtyFive_upper_record M hM
  omega

/-- Explicit integer solution to the unstratified coupled neighborhood-load system at `(n = 36, T = 230)`. -/
def unstratifiedWitnessThirtySix : UnstratifiedFlowWitness :=
  { nr := [0, 0, 0, 0, 0, 6, 10, 20, 0, 0, 0, 0, 0, 0, 0], nc := [0, 0, 0, 0, 0, 0, 28, 2, 6, 0, 0, 0, 0, 0, 0], flow := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 28, 14, 18, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ] }

theorem unstratified_barrier_thirtySix :
    IsValidUnstratifiedFlow 36 230 15 unstratifiedWitnessThirtySix ∧
      ¬∃ M : BinaryMatrix 36, RectangleFree M ∧ totalOnes M = 230 := by
  refine ⟨isValidUnstratifiedFlow_of_check rfl, ?_⟩
  rintro ⟨M, hM, hT⟩
  have hub := zarankiewicz_thirtySix_upper_record M hM
  omega

/-- Explicit integer solution to the unstratified coupled neighborhood-load system at `(n = 37, T = 239)`. -/
def unstratifiedWitnessThirtySeven : UnstratifiedFlowWitness :=
  { nr := [0, 0, 0, 0, 0, 2, 18, 15, 2, 0, 0, 0, 0, 0, 0], nc := [0, 0, 0, 0, 0, 2, 18, 15, 2, 0, 0, 0, 0, 0, 0], flow := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 10, 90, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 90, 15, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ] }

theorem unstratified_barrier_thirtySeven :
    IsValidUnstratifiedFlow 37 239 15 unstratifiedWitnessThirtySeven ∧
      ¬∃ M : BinaryMatrix 37, RectangleFree M ∧ totalOnes M = 239 := by
  refine ⟨isValidUnstratifiedFlow_of_check rfl, ?_⟩
  rintro ⟨M, hM, hT⟩
  have hub := zarankiewicz_thirtySeven_upper_record M hM
  omega

/-- Explicit integer solution to the unstratified coupled neighborhood-load system at `(n = 38, T = 247)`. -/
def unstratifiedWitnessThirtyEight : UnstratifiedFlowWitness :=
  { nr := [0, 0, 0, 0, 0, 4, 13, 19, 2, 0, 0, 0, 0, 0, 0], nc := [0, 0, 0, 0, 0, 2, 19, 13, 4, 0, 0, 0, 0, 0, 0], flow := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 18, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 3, 1, 65, 9, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 102, 26, 5, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ] }

theorem unstratified_barrier_thirtyEight :
    IsValidUnstratifiedFlow 38 247 15 unstratifiedWitnessThirtyEight ∧
      ¬∃ M : BinaryMatrix 38, RectangleFree M ∧ totalOnes M = 247 := by
  refine ⟨isValidUnstratifiedFlow_of_check rfl, ?_⟩
  rintro ⟨M, hM, hT⟩
  have hub := zarankiewicz_thirtyEight_upper_record M hM
  omega

end TruthMines.ZarankiewiczExtremalBounds
