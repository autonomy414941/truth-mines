module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.AdversarialTraceSeparation
public import TruthMines.Results.FaultTolerantVerifierBarrier.Statement

/-!
# Two-Dimensional `3^s × 2^k` Shor Binary CSS Quantum Error-Correcting Code

Constructs the `[[3^s · 2^k, 1, min(2^k, 3^s)]]` two-dimensional Shor Calderbank–Shor–Steane (CSS)
code `shorCSSCode s k : CSSOneLogicalCode (3^s * 2^k)` (`ABN24` §3.2 & §6.2; `BGV26` §2.1.2, p. 8)
with `r_Z = 3^s` odd rows of width `r_X = 2^k`, and proves:
1. Exact two-vector test characterizations of the symplectic duals `(C_Z^⊥)^⊥` (row-constant
   matrices) and `(C_X^⊥)^⊥` (matrices with equal row parities across all `3^s` rows);
2. Full `CSSOneLogicalCode` axioms (`𝔽₂`-linearity, symplectic orthogonality, logical
   anticommutation `mod2Dot xBar zBar = 1`, and `1`-logical-qubit completeness
   `C_Z = C_X^⊥ ⊔ (C_X^⊥ + xBar)`);
3. Exact two-sided quantum distance `HasTwoSidedCSSDistance (shorCSSCode s k) (min (2^k) (3^s))`
   (in particular, `HasTwoSidedCSSDistance (shorCSSCode s (2 * s)) (3^s)` with polynomial growth in
   circuit depth); and
4. Exact row-wise GHZ tensor-product factorization of the dual-basis logical states:
   `cssLogicalPhase (shorCSSCode s k) 0 = ⨂_{a : Fin (3^s)} ghzPlusVec k` (`|+_L⟩`) and
   `cssLogicalPhase (shorCSSCode s k) 1 = ⨂_{a : Fin (3^s)} ghzMinusVec k` (`|-_L⟩`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Row-Column Indexing and Weight / Symplectic Inner-Product Decompositions -/

/-- Canonical index `0 : Fin (3 ^ s)`. -/
def shorRowZero (s : ℕ) : Fin (3 ^ s) :=
  ⟨0, Nat.pos_of_ne_zero (pow_ne_zero s (by decide))⟩

/-- Canonical index `0 : Fin (2 ^ k)`. -/
def shorColZero (k : ℕ) : Fin (2 ^ k) :=
  ⟨0, Nat.pos_of_ne_zero (pow_ne_zero k (by decide))⟩

/-- Extract row `a : Fin (3 ^ s)` of an `m = 3^s · 2^k`-bit word via `finProdFinEquiv`. -/
def shorRowSlice {s k : ℕ} (w : Qubits (Fin (3 ^ s * 2 ^ k))) (a : Fin (3 ^ s)) : TreeBits k :=
  fun b => w (finProdFinEquiv (a, b))

/-- Assemble an `m = 3^s · 2^k`-bit word from its `3^s` rows of width `2^k`. -/
def shorOfRows {s k : ℕ} (rows : Fin (3 ^ s) → TreeBits k) : Qubits (Fin (3 ^ s * 2 ^ k)) :=
  fun i => rows (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem shorRowSlice_ofRows {s k : ℕ} (rows : Fin (3 ^ s) → TreeBits k)
    (a : Fin (3 ^ s)) :
    shorRowSlice (shorOfRows rows) a = rows a := by
  funext b
  simp [shorRowSlice, shorOfRows]

@[simp] theorem shorOfRows_rowSlice {s k : ℕ} (w : Qubits (Fin (3 ^ s * 2 ^ k))) :
    shorOfRows (shorRowSlice w) = w := by
  funext i
  dsimp only [shorRowSlice, shorOfRows]
  rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

@[simp] theorem shorRowSlice_zero (s k : ℕ) (a : Fin (3 ^ s)) :
    shorRowSlice (0 : Qubits (Fin (3 ^ s * 2 ^ k))) a = 0 := rfl

@[simp] theorem shorRowSlice_add {s k : ℕ} (u v : Qubits (Fin (3 ^ s * 2 ^ k)))
    (a : Fin (3 ^ s)) :
    shorRowSlice (u + v) a = shorRowSlice u a + shorRowSlice v a := rfl

theorem mod2Dot_eq_sum_rows {s k : ℕ} (x y : Qubits (Fin (3 ^ s * 2 ^ k))) :
    mod2Dot x y =
      ∑ a : Fin (3 ^ s), ∑ b : Fin (2 ^ k), shorRowSlice x a b * shorRowSlice y a b := by
  unfold mod2Dot dotProduct
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

theorem hammingWeight_eq_sum_rows {s k : ℕ} (x : Qubits (Fin (3 ^ s * 2 ^ k))) :
    hammingWeight x = ∑ a : Fin (3 ^ s), hammingWeight (shorRowSlice x a) := by
  have h1 : ∀ {m : ℕ} (z : Qubits (Fin m)),
      hammingWeight z = ∑ i : Fin m, if z i ≠ 0 then 1 else 0 := by
    intro m z
    unfold hammingWeight hammingNorm
    rw [Finset.card_filter]
  rw [h1 x, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1 (shorRowSlice x a)]
  rfl

theorem fin2_eq_of_add_eq_zero {a b : Fin 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

theorem sum_fin_const_one_fin2 (m : ℕ) :
    (∑ _i : Fin m, (1 : Fin 2)) = if m % 2 = 1 then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, ih]
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hmod with h0 | h1
      · have h1' : (m + 1) % 2 = 1 := by omega
        simp [h0, h1']
      · have h0' : (m + 1) % 2 = 0 := by omega
        simp [h1, h0']

theorem three_pow_mod_two (s : ℕ) : (3 ^ s) % 2 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]

/-! ## 2. Stabilizer Subspaces `C_X^⊥`, `C_Z^⊥`, and Exact Symplectic Duals -/

/-- Representative bit `y_{a, 0}` of row `a` in a `3^s × 2^k` binary word. -/
def shorRowBit {s k : ℕ} (y : Qubits (Fin (3 ^ s * 2 ^ k))) (a : Fin (3 ^ s)) : Fin 2 :=
  shorRowSlice y a (shorColZero k)

/-- `𝔽₂` row parity `∑_{b : Fin (2^k)} w_{a, b}` of row `a`. -/
def shorRowParity {s k : ℕ} (w : Qubits (Fin (3 ^ s * 2 ^ k))) (a : Fin (3 ^ s)) : Fin 2 :=
  ∑ b : Fin (2 ^ k), shorRowSlice w a b

/-- Row-constant subspace `C_Z`: every row `a` is either `0^{2^k}` or `1^{2^k}`. -/
def IsShorRowConstant {s k : ℕ} (y : Qubits (Fin (3 ^ s * 2 ^ k))) : Prop :=
  ∀ (a : Fin (3 ^ s)) (b : Fin (2 ^ k)), shorRowSlice y a b = shorRowBit y a

instance instDecidablePredIsShorRowConstant (s k : ℕ) :
    DecidablePred (@IsShorRowConstant s k) := by
  unfold IsShorRowConstant
  infer_instance

/-- `X`-stabilizer subspace `C_X^⊥`: row-constant words whose `3^s` row bits sum to `0 ∈ 𝔽₂`. -/
def IsShorCXperp {s k : ℕ} (y : Qubits (Fin (3 ^ s * 2 ^ k))) : Prop :=
  IsShorRowConstant y ∧ (∑ a : Fin (3 ^ s), shorRowBit y a) = 0

instance instDecidablePredIsShorCXperp (s k : ℕ) :
    DecidablePred (@IsShorCXperp s k) := by
  unfold IsShorCXperp
  infer_instance

/-- `Z`-stabilizer subspace `C_Z^⊥`: words whose every row `a` has even parity `∑_b v_{a, b} = 0`. -/
def IsShorCZperp {s k : ℕ} (v : Qubits (Fin (3 ^ s * 2 ^ k))) : Prop :=
  ∀ a : Fin (3 ^ s), shorRowParity v a = 0

instance instDecidablePredIsShorCZperp (s k : ℕ) :
    DecidablePred (@IsShorCZperp s k) := by
  unfold IsShorCZperp
  infer_instance

/-- Finset of `X`-stabilizer words `C_X^⊥`. -/
def shorCXperpFinset (s k : ℕ) : Finset (Qubits (Fin (3 ^ s * 2 ^ k))) :=
  Finset.univ.filter IsShorCXperp

/-- Finset of `Z`-stabilizer words `C_Z^⊥`. -/
def shorCZperpFinset (s k : ℕ) : Finset (Qubits (Fin (3 ^ s * 2 ^ k))) :=
  Finset.univ.filter IsShorCZperp

/-- Logical `X̄_L = 1^{3^s · 2^k}` (all-ones word). -/
def shorXBar (s k : ℕ) : Qubits (Fin (3 ^ s * 2 ^ k)) :=
  fun _ => 1

/-- Logical `Z̄_L`: column-`0` indicator (`1` on `(a, 0)` for all `a : Fin (3^s)`, `0` elsewhere). -/
def shorZBar (s k : ℕ) : Qubits (Fin (3 ^ s * 2 ^ k)) :=
  shorOfRows (fun _ b => if b = shorColZero k then 1 else 0)

@[simp] theorem shorRowBit_zero (s k : ℕ) (a : Fin (3 ^ s)) :
    shorRowBit (0 : Qubits (Fin (3 ^ s * 2 ^ k))) a = 0 := rfl

@[simp] theorem shorRowBit_add {s k : ℕ} (u v : Qubits (Fin (3 ^ s * 2 ^ k))) (a : Fin (3 ^ s)) :
    shorRowBit (u + v) a = shorRowBit u a + shorRowBit v a := rfl

@[simp] theorem shorRowParity_zero (s k : ℕ) (a : Fin (3 ^ s)) :
    shorRowParity (0 : Qubits (Fin (3 ^ s * 2 ^ k))) a = 0 := by
  simp [shorRowParity]

@[simp] theorem shorRowParity_add {s k : ℕ} (u v : Qubits (Fin (3 ^ s * 2 ^ k)))
    (a : Fin (3 ^ s)) :
    shorRowParity (u + v) a = shorRowParity u a + shorRowParity v a := by
  unfold shorRowParity
  rw [← Finset.sum_add_distrib]
  rfl

theorem mod2Dot_of_isShorRowConstant {s k : ℕ} {c : Qubits (Fin (3 ^ s * 2 ^ k))}
    (hc : IsShorRowConstant c) (w : Qubits (Fin (3 ^ s * 2 ^ k))) :
    mod2Dot c w = ∑ a : Fin (3 ^ s), shorRowBit c a * shorRowParity w a := by
  rw [mod2Dot_eq_sum_rows]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold shorRowParity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hc a b]

/-- Exact characterization `(C_Z^⊥)^⊥ = C_Z` via two-bit intra-row test vectors. -/
theorem ortho_shorCZperp_iff_isShorRowConstant {s k : ℕ}
    (c : Qubits (Fin (3 ^ s * 2 ^ k))) :
    (∀ v ∈ shorCZperpFinset s k, mod2Dot c v = 0) ↔ IsShorRowConstant c := by
  constructor
  · intro hortho a b
    by_cases hb : b = shorColZero k
    · subst hb; rfl
    · let v : Qubits (Fin (3 ^ s * 2 ^ k)) :=
        shorOfRows fun a' b' =>
          if a' = a ∧ (b' = b ∨ b' = shorColZero k) then 1 else 0
      have hv : v ∈ shorCZperpFinset s k := by
        simp only [shorCZperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a'
        unfold shorRowParity
        rw [shorRowSlice_ofRows]
        by_cases ha : a' = a
        · subst ha
          have hpair :
              (∑ b' : Fin (2 ^ k),
                if a' = a' ∧ (b' = b ∨ b' = shorColZero k) then (1 : Fin 2) else 0) =
              ∑ b' ∈ ({b, shorColZero k} : Finset (Fin (2 ^ k))), (1 : Fin 2) := by
            rw [← Finset.sum_filter]
            congr 1
            ext b'
            simp
          rw [hpair, Finset.sum_pair hb]
          decide
        · simp [ha]
      have hdot := hortho v hv
      rw [mod2Dot_eq_sum_rows] at hdot
      simp only [v, shorRowSlice_ofRows] at hdot
      rw [Finset.sum_eq_single a] at hdot
      · have hrow :
            (∑ b' : Fin (2 ^ k),
              shorRowSlice c a b' *
                (if a = a ∧ (b' = b ∨ b' = shorColZero k) then (1 : Fin 2) else 0)) =
            shorRowSlice c a b + shorRowSlice c a (shorColZero k) := by
          have hsub :
              (∑ b' : Fin (2 ^ k),
                shorRowSlice c a b' *
                  (if a = a ∧ (b' = b ∨ b' = shorColZero k) then (1 : Fin 2) else 0)) =
              ∑ b' ∈ ({b, shorColZero k} : Finset (Fin (2 ^ k))), shorRowSlice c a b' := by
            have hsub1 :
                (∑ b' : Fin (2 ^ k),
                  shorRowSlice c a b' *
                    (if a = a ∧ (b' = b ∨ b' = shorColZero k) then (1 : Fin 2) else 0)) =
                ∑ b' ∈ ({b, shorColZero k} : Finset (Fin (2 ^ k))),
                  shorRowSlice c a b' *
                    (if a = a ∧ (b' = b ∨ b' = shorColZero k) then (1 : Fin 2) else 0) := by
              symm
              refine Finset.sum_subset
                (Finset.subset_univ ({b, shorColZero k} : Finset (Fin (2 ^ k)))) fun b' _ hb' => ?_
              have h1 : b' ≠ b := fun h => hb' (by simp [h])
              have h2 : b' ≠ shorColZero k := fun h => hb' (by simp [h])
              simp [h1, h2]
            rw [hsub1]
            refine Finset.sum_congr rfl fun b' hb' => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with rfl | rfl <;> simp
          rw [hsub, Finset.sum_pair hb]
        rw [hrow] at hdot
        exact fin2_eq_of_add_eq_zero hdot
      · intro a' _ ha'
        simp [ha']
      · intro ha; exact (ha (Finset.mem_univ a)).elim
  · intro hc v hv
    simp only [shorCZperpFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [mod2Dot_of_isShorRowConstant hc v]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hv a, mul_zero]

/-- Exact characterization `(C_X^⊥)^⊥ = C_X` via two-row constant test vectors. -/
theorem ortho_shorCXperp_iff_eq_rowParity {s k : ℕ}
    (w : Qubits (Fin (3 ^ s * 2 ^ k))) :
    (∀ u ∈ shorCXperpFinset s k, mod2Dot u w = 0) ↔
      (∀ a : Fin (3 ^ s), shorRowParity w a = shorRowParity w (shorRowZero s)) := by
  constructor
  · intro hortho a
    by_cases ha : a = shorRowZero s
    · subst ha; rfl
    · let u : Qubits (Fin (3 ^ s * 2 ^ k)) :=
        shorOfRows fun a' _ => if a' = a ∨ a' = shorRowZero s then 1 else 0
      have hu_const : IsShorRowConstant u := by
        intro a' b'
        simp [u, shorRowBit]
      have hu : u ∈ shorCXperpFinset s k := by
        simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hu_const, ?_⟩
        have hsum :
            (∑ a' : Fin (3 ^ s), shorRowBit u a') =
              ∑ a' ∈ ({a, shorRowZero s} : Finset (Fin (3 ^ s))), (1 : Fin 2) := by
          unfold shorRowBit
          simp only [u, shorRowSlice_ofRows]
          rw [← Finset.sum_filter]
          congr 1
          ext a'
          simp
        rw [hsum, Finset.sum_pair ha]
        decide
      have hdot := hortho u hu
      rw [mod2Dot_of_isShorRowConstant hu_const w] at hdot
      have hsum2 :
          (∑ a' : Fin (3 ^ s), shorRowBit u a' * shorRowParity w a') =
            shorRowParity w a + shorRowParity w (shorRowZero s) := by
        have hpair :
            (∑ a' ∈ ({a, shorRowZero s} : Finset (Fin (3 ^ s))),
              shorRowBit u a' * shorRowParity w a') =
            ∑ a' ∈ ({a, shorRowZero s} : Finset (Fin (3 ^ s))), shorRowParity w a' := by
          refine Finset.sum_congr rfl fun a' ha' => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
          unfold shorRowBit
          rcases ha' with rfl | rfl <;> simp [u]
        have hsub' :
            (∑ a' : Fin (3 ^ s), shorRowBit u a' * shorRowParity w a') =
              ∑ a' ∈ ({a, shorRowZero s} : Finset (Fin (3 ^ s))),
                shorRowBit u a' * shorRowParity w a' := by
          symm
          refine Finset.sum_subset
            (Finset.subset_univ ({a, shorRowZero s} : Finset (Fin (3 ^ s)))) fun a' _ ha' => ?_
          have h1 : a' ≠ a := fun h => ha' (by simp [h])
          have h2 : a' ≠ shorRowZero s := fun h => ha' (by simp [h])
          unfold shorRowBit
          simp [u, h1, h2]
        rw [hsub', hpair, Finset.sum_pair ha]
      rw [hsum2] at hdot
      exact fin2_eq_of_add_eq_zero hdot
  · intro heq u hu
    simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [mod2Dot_of_isShorRowConstant hu.1 w]
    have hpull :
        (∑ a : Fin (3 ^ s), shorRowBit u a * shorRowParity w a) =
          (∑ a : Fin (3 ^ s), shorRowBit u a) * shorRowParity w (shorRowZero s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [heq a]
    rw [hpull, hu.2, zero_mul]

/-! ## 3. Construction of `shorCSSCode` and Two-Sided CSS Distance Proof -/

theorem isShorRowConstant_shorXBar (s k : ℕ) : IsShorRowConstant (shorXBar s k) :=
  fun _ _ => rfl

theorem sum_shorRowBit_shorXBar (s k : ℕ) :
    (∑ a : Fin (3 ^ s), shorRowBit (shorXBar s k) a) = 1 := by
  have h1 : ∀ a : Fin (3 ^ s), shorRowBit (shorXBar s k) a = 1 := fun _ => rfl
  simp_rw [h1, sum_fin_const_one_fin2, three_pow_mod_two]
  rfl

theorem shorRowParity_shorZBar (s k : ℕ) (a : Fin (3 ^ s)) :
    shorRowParity (shorZBar s k) a = 1 := by
  unfold shorRowParity shorZBar
  rw [shorRowSlice_ofRows]
  simp

/-- The `[[3^s · 2^k, 1]]` two-dimensional Shor binary CSS code. -/
def shorCSSCode (s k : ℕ) : CSSOneLogicalCode (3 ^ s * 2 ^ k) where
  CXperp := shorCXperpFinset s k
  CZperp := shorCZperpFinset s k
  hZeroX := by
    simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ _ => rfl, by simp⟩
  hAddX := by
    intro u hu v hv
    simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    refine ⟨fun a b => ?_, ?_⟩
    · simp only [shorRowSlice_add, Pi.add_apply, shorRowBit_add, hu.1 a b, hv.1 a b]
    · simp only [shorRowBit_add]
      rw [Finset.sum_add_distrib, hu.2, hv.2, add_zero]
  hZeroZ := by
    simp only [shorCZperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a; simp
  hAddZ := by
    intro u hu v hv
    simp only [shorCZperpFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    intro a
    rw [shorRowParity_add, hu a, hv a, add_zero]
  hOrtho := by
    intro u hu v hv
    simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact (ortho_shorCZperp_iff_isShorRowConstant u).2 hu.1 v hv
  xBar := shorXBar s k
  zBar := shorZBar s k
  hxBar_in_CZ := (ortho_shorCZperp_iff_isShorRowConstant (shorXBar s k)).2
    (isShorRowConstant_shorXBar s k)
  hxBar_not_CXperp := by
    simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShorCXperp,
      not_and]
    intro _
    rw [sum_shorRowBit_shorXBar]
    decide
  hzBar_in_CX := by
    intro u hu
    exact (ortho_shorCXperp_iff_eq_rowParity (shorZBar s k)).2
      (fun a => by simp [shorRowParity_shorZBar]) u hu
  hzBar_not_CZperp := by
    simp only [shorCZperpFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShorCZperp,
      not_forall]
    exact ⟨shorRowZero s, by rw [shorRowParity_shorZBar]; decide⟩
  hAnticomm := by
    rw [mod2Dot_of_isShorRowConstant (isShorRowConstant_shorXBar s k) (shorZBar s k)]
    simp_rw [shorRowParity_shorZBar, mul_one]
    exact sum_shorRowBit_shorXBar s k
  hOneLogical := by
    intro c hc
    have hconst : IsShorRowConstant c := (ortho_shorCZperp_iff_isShorRowConstant c).1 hc
    rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ s), shorRowBit c a) with h0 | h1
    · left
      simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hconst, h0⟩
    · right
      simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a b => ?_, ?_⟩
      · simp only [shorRowSlice_add, Pi.add_apply, shorRowBit_add, hconst a b,
          isShorRowConstant_shorXBar s k a b]
      · simp only [shorRowBit_add]
        rw [Finset.sum_add_distrib, h1, sum_shorRowBit_shorXBar]
        decide

/-- Exact two-sided quantum CSS distance `min(2^k, 3^s)` of `shorCSSCode s k`. -/
theorem hasTwoSidedCSSDistance_shorCSSCode (s k : ℕ) :
    HasTwoSidedCSSDistance (shorCSSCode s k) (min (2 ^ k) (3 ^ s)) := by
  constructor
  · intro c hc hnot
    have hconst : IsShorRowConstant c := (ortho_shorCZperp_iff_isShorRowConstant c).1 hc
    have hsum_ne : (∑ a : Fin (3 ^ s), shorRowBit c a) ≠ 0 := by
      intro h0
      apply hnot
      change c ∈ shorCXperpFinset s k
      simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hconst, h0⟩
    have hex : ∃ a₁ : Fin (3 ^ s), shorRowBit c a₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsum_ne (Finset.sum_eq_zero fun a _ => hall a)
    rcases hex with ⟨a₁, ha₁⟩
    have hrow_wt : hammingWeight (shorRowSlice c a₁) = 2 ^ k := by
      unfold hammingWeight hammingNorm
      have hall1 : Finset.univ.filter (fun b : Fin (2 ^ k) => shorRowSlice c a₁ b ≠ 0) =
          Finset.univ := by
        ext b
        simp [hconst a₁ b, ha₁]
      rw [hall1, Finset.card_univ, Fintype.card_fin]
    calc
      min (2 ^ k) (3 ^ s) ≤ 2 ^ k := Nat.min_le_left _ _
      _ = hammingWeight (shorRowSlice c a₁) := hrow_wt.symm
      _ ≤ ∑ a : Fin (3 ^ s), hammingWeight (shorRowSlice c a) :=
            Finset.single_le_sum (f := fun a : Fin (3 ^ s) => hammingWeight (shorRowSlice c a))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₁)
      _ = hammingWeight c := (hammingWeight_eq_sum_rows c).symm
  · intro w hw hnot
    have heq : ∀ a : Fin (3 ^ s), shorRowParity w a = shorRowParity w (shorRowZero s) :=
      (ortho_shorCXperp_iff_eq_rowParity w).1 hw
    have hp_ne : shorRowParity w (shorRowZero s) ≠ 0 := by
      intro h0
      apply hnot
      change w ∈ shorCZperpFinset s k
      simp only [shorCZperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a
      rw [heq a, h0]
    have hpos : ∀ a : Fin (3 ^ s), 1 ≤ hammingWeight (shorRowSlice w a) := by
      intro a
      have hpa : shorRowParity w a ≠ 0 := by rw [heq a]; exact hp_ne
      have hex_b : ∃ b : Fin (2 ^ k), shorRowSlice w a b ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hpa (Finset.sum_eq_zero fun b _ => hall b)
      rcases hex_b with ⟨b, hb⟩
      unfold hammingWeight hammingNorm
      exact Finset.card_pos.2 ⟨b, by simp [hb]⟩
    calc
      min (2 ^ k) (3 ^ s) ≤ 3 ^ s := Nat.min_le_right _ _
      _ = ∑ _a : Fin (3 ^ s), 1 := by simp
      _ ≤ ∑ a : Fin (3 ^ s), hammingWeight (shorRowSlice w a) :=
            Finset.sum_le_sum fun a _ => hpos a
      _ = hammingWeight w := (hammingWeight_eq_sum_rows w).symm

/-- For `k = 2 * s` (`2^k = 4^s ≥ 3^s`), `shorCSSCode s (2 * s)` has exact two-sided distance
`3^s`. -/
theorem hasTwoSidedCSSDistance_shorCSSCode_double (s : ℕ) :
    HasTwoSidedCSSDistance (shorCSSCode s (2 * s)) (3 ^ s) := by
  have hle : 3 ^ s ≤ 2 ^ (2 * s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) s
  have hmin : min (2 ^ (2 * s)) (3 ^ s) = 3 ^ s := Nat.min_eq_right hle
  simpa [hmin] using hasTwoSidedCSSDistance_shorCSSCode s (2 * s)

/-! ## 4. Cardinality of `C_X^⊥` and Exact GHZ Row Factorization of `|±_L⟩` -/

/-- Extend a `(3^s - 1)`-bit tail vector to a zero-sum `3^s`-bit row vector. -/
def shorRowValOfTail {s : ℕ} (f : Fin (3 ^ s - 1) → Fin 2) (a : Fin (3 ^ s)) : Fin 2 :=
  if h0 : a.1 = 0 then
    ∑ i : Fin (3 ^ s - 1), f i
  else
    have hlt : a.1 - 1 < 3 ^ s - 1 := by omega
    f ⟨a.1 - 1, hlt⟩

/-- Assemble the `C_X^⊥` word corresponding to a `(3^s - 1)`-bit tail vector `f`. -/
def shorWordOfTail (s k : ℕ) (f : Fin (3 ^ s - 1) → Fin 2) : Qubits (Fin (3 ^ s * 2 ^ k)) :=
  shorOfRows (s := s) (k := k) (fun a _ => shorRowValOfTail f a)

theorem shorWordOfTail_mem_CXperp (s k : ℕ) (f : Fin (3 ^ s - 1) → Fin 2) :
    shorWordOfTail s k f ∈ (shorCSSCode s k).CXperp := by
  change shorWordOfTail s k f ∈ shorCXperpFinset s k
  simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hconst : IsShorRowConstant (shorWordOfTail s k f) := by
    intro a b
    simp [shorWordOfTail, shorRowBit]
  refine ⟨hconst, ?_⟩
  have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
  have hbit : ∀ a : Fin (3 ^ s),
      shorRowBit (shorWordOfTail s k f) a = shorRowValOfTail f a := by
    intro a
    simp [shorWordOfTail, shorRowBit]
  simp_rw [hbit]
  let e : Fin (1 + (3 ^ s - 1)) ≃ Fin (3 ^ s) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hleft : (∑ x : Fin 1, shorRowValOfTail f (e (Fin.castAdd (3 ^ s - 1) x))) =
      ∑ i : Fin (3 ^ s - 1), f i := by
    rw [Fin.sum_univ_one]
    have he0 : (e (Fin.castAdd (3 ^ s - 1) 0)).1 = 0 := rfl
    simp [shorRowValOfTail, he0]
  have hright : (∑ i : Fin (3 ^ s - 1), shorRowValOfTail f (e (Fin.natAdd 1 i))) =
      ∑ i : Fin (3 ^ s - 1), f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hei : (e (Fin.natAdd 1 i)).1 = 1 + i.1 := rfl
    have hne : (e (Fin.natAdd 1 i)).1 ≠ 0 := by omega
    have hidx : (⟨(e (Fin.natAdd 1 i)).1 - 1, by omega⟩ : Fin (3 ^ s - 1)) = i := by
      ext; dsimp; omega
    simp [shorRowValOfTail, hne, hidx]
  rw [hleft, hright, fin2_add_self]

/-- Bijection between `C_X^⊥` and free `(3^s - 1)`-bit vectors `(Fin (3^s - 1) → Fin 2)`. -/
def shorCXperpEquiv (s k : ℕ) :
    {y : Qubits (Fin (3 ^ s * 2 ^ k)) // y ∈ (shorCSSCode s k).CXperp} ≃
      (Fin (3 ^ s - 1) → Fin 2) where
  toFun y i :=
    have hi : i.1 + 1 < 3 ^ s := by
      have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
      omega
    shorRowBit y.1 ⟨i.1 + 1, hi⟩
  invFun f := ⟨shorWordOfTail s k f, shorWordOfTail_mem_CXperp s k f⟩
  left_inv y := by
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    funext idx
    dsimp only
    have hy' : IsShorCXperp y := by
      simpa [shorCSSCode, shorCXperpFinset] using hy
    have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
    let p := finProdFinEquiv.symm idx
    have hy_idx : y idx = shorRowBit y p.1 := by
      have hp : idx = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply idx).symm
      rw [hp]
      exact hy'.1 p.1 p.2
    have hword_idx :
        shorWordOfTail s k (fun i => shorRowBit y ⟨i.1 + 1, by omega⟩) idx =
          shorRowValOfTail (fun i => shorRowBit y ⟨i.1 + 1, by omega⟩) p.1 := rfl
    rw [hy_idx, hword_idx]
    unfold shorRowValOfTail
    by_cases hp0 : p.1.1 = 0
    · simp only [hp0, ↓reduceDIte]
      have hsplit : (∑ a : Fin (3 ^ s), shorRowBit y a) =
          shorRowBit y p.1 +
            ∑ i : Fin (3 ^ s - 1),
              shorRowBit y ⟨i.1 + 1, by omega⟩ := by
        let e : Fin (1 + (3 ^ s - 1)) ≃ Fin (3 ^ s) := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        congr 1
        · rw [Fin.sum_univ_one]
          congr 1
          ext; exact hp0.symm
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          ext; dsimp [e]; omega
      have hzero := hy'.2
      rw [hsplit] at hzero
      exact (fin2_eq_of_add_eq_zero hzero).symm
    · simp only [hp0, ↓reduceDIte]
      congr 1
      ext; dsimp; omega
  right_inv f := by
    funext i
    dsimp only
    simp only [shorWordOfTail, shorRowBit, shorRowSlice_ofRows, shorRowValOfTail]
    have hne : (⟨i.1 + 1, by have : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide); omega⟩ :
        Fin (3 ^ s)).1 ≠ 0 := by
      dsimp; omega
    simp only [hne, ↓reduceDIte]
    congr 1

theorem card_shorCXperp (s k : ℕ) :
    (shorCSSCode s k).CXperp.card = 2 ^ (3 ^ s - 1) := by
  have hcard := Fintype.card_congr (shorCXperpEquiv s k)
  rw [Fintype.card_coe, Fintype.card_pi_const] at hcard
  simpa using hcard

/-- Row-level `|GHZ_±⟩` state on `2^k` wires (`b = 0` is `ghzPlusVec k`, `b = 1` is
`ghzMinusVec k`). -/
def ghzPhaseVec (k : ℕ) (b : Fin 2) : TreeBits k → ℂ :=
  if b = 0 then ghzPlusVec k else ghzMinusVec k

theorem ghzPhaseVec_apply_of_const (k : ℕ) (b u : Fin 2) :
    ghzPhaseVec k b (fun _ => u) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if b = 1 ∧ u = 1 then (-1 : ℂ) else 1) := by
  have hne : (0 : TreeBits k) ≠ onesBits k := (onesBits_ne_zero k).symm
  fin_cases b <;> fin_cases u
  · have h0 : (fun _ : Fin (2 ^ k) => (0 : Fin 2)) = (0 : TreeBits k) := rfl
    simp [ghzPhaseVec, ghzPlusVec, outKet, h0, hne]
  · have h1 : (fun _ : Fin (2 ^ k) => (1 : Fin 2)) = onesBits k := rfl
    simp [ghzPhaseVec, ghzPlusVec, outKet, h1, hne.symm]
  · have h0 : (fun _ : Fin (2 ^ k) => (0 : Fin 2)) = (0 : TreeBits k) := rfl
    simp [ghzPhaseVec, ghzMinusVec, outKet, h0, hne]
  · have h1 : (fun _ : Fin (2 ^ k) => (1 : Fin 2)) = onesBits k := rfl
    simp [ghzPhaseVec, ghzMinusVec, outKet, h1, hne.symm]

theorem ghzPhaseVec_eq_zero_of_not_const {k : ℕ} (b : Fin 2) {row : TreeBits k}
    (h0 : row ≠ 0) (h1 : row ≠ onesBits k) :
    ghzPhaseVec k b row = 0 := by
  fin_cases b <;> simp [ghzPhaseVec, ghzPlusVec, ghzMinusVec, outKet, h0, h1]

theorem prod_fin2_sign {m : ℕ} (u : Fin m → Fin 2) :
    (∏ i : Fin m, (if u i = 1 then (-1 : ℂ) else 1)) =
      if (∑ i : Fin m, u i) = 0 then 1 else -1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih]
      rcases fin2_eq_zero_or_one (∑ i : Fin m, u i.castSucc) with hs0 | hs1 <;>
        rcases fin2_eq_zero_or_one (u (Fin.last m)) with hl0 | hl1
      · rw [hs0, hl0]; simp
      · rw [hs0, hl1]; simp
      · rw [hs1, hl0]; simp
      · rw [hs1, hl1]; simp

theorem real_sqrt_two_pow (m : ℕ) : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ m), ih, pow_succ]

/-- Exact GHZ row factorization of `|+_L⟩` (`z = 0`) and `|-_L⟩` (`z = 1`) for `shorCSSCode s k`:
`cssLogicalPhase (shorCSSCode s k) z y = ∏_{a : Fin (3^s)} ghzPhaseVec k z (shorRowSlice y a)`. -/
theorem cssLogicalPhase_shorCSSCode (s k : ℕ) (z : Fin 2)
    (y : Qubits (Fin (3 ^ s * 2 ^ k))) :
    cssLogicalPhase (shorCSSCode s k) z y =
      ∏ a : Fin (3 ^ s), ghzPhaseVec k z (shorRowSlice y a) := by
  by_cases hconst : IsShorRowConstant y
  · have hrow_eq : ∀ a : Fin (3 ^ s), shorRowSlice y a = (fun _ => shorRowBit y a) := by
      intro a; funext b; exact hconst a b
    simp_rw [hrow_eq, ghzPhaseVec_apply_of_const]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnorm :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((shorCSSCode s k).CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (3 ^ s) := by
      rw [card_shorCXperp]
      have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow]
      congr 1
      have hsqrt_pow : Real.sqrt ((2 ^ (3 ^ s - 1) : ℕ) : ℝ) =
          (Real.sqrt 2) ^ (3 ^ s - 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, real_sqrt_two_pow]
      rw [hsqrt_pow, ← inv_pow, ← pow_succ', Nat.sub_add_cancel hpos]
    have hmem0 : y ∈ (shorCSSCode s k).CXperp ↔
        (∑ a : Fin (3 ^ s), shorRowBit y a) = 0 := by
      change y ∈ shorCXperpFinset s k ↔ _
      simp [shorCXperpFinset, IsShorCXperp, hconst]
    have hmem1 : y + (shorCSSCode s k).xBar ∈ (shorCSSCode s k).CXperp ↔
        (∑ a : Fin (3 ^ s), shorRowBit y a) = 1 := by
      have hconst1 : IsShorRowConstant (y + shorXBar s k) := by
        intro a b
        simp only [shorRowSlice_add, Pi.add_apply, shorRowBit_add, hconst a b,
          isShorRowConstant_shorXBar s k a b]
      change y + shorXBar s k ∈ shorCXperpFinset s k ↔ _
      simp only [shorCXperpFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShorCXperp,
        hconst1, true_and, shorRowBit_add]
      rw [Finset.sum_add_distrib, sum_shorRowBit_shorXBar]
      rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ s), shorRowBit y a) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    unfold cssLogicalPhase cssLogicalZero cssLogicalOne
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ s), shorRowBit y a) with hs0 | hs1
    · have hy0 : y ∈ (shorCSSCode s k).CXperp := hmem0.2 hs0
      have hy1 : y + (shorCSSCode s k).xBar ∉ (shorCSSCode s k).CXperp := by
        rw [hmem1, hs0]; decide
      rcases fin2_eq_zero_or_one z with rfl | rfl
      · simp only [hy0, hy1, h01, ↓reduceIte, mul_zero, add_zero, false_and,
          Finset.prod_const_one, mul_one]
        exact hnorm
      · have hp := prod_fin2_sign (fun a : Fin (3 ^ s) => shorRowBit y a)
        rw [hs0] at hp
        simp only [hy0, hy1, h10, ↓reduceIte, mul_zero, add_zero, true_and]
        rw [hp]
        simp only [↓reduceIte, mul_one]
        exact hnorm
    · have hy0 : y ∉ (shorCSSCode s k).CXperp := by
        rw [hmem0, hs1]; decide
      have hy1 : y + (shorCSSCode s k).xBar ∈ (shorCSSCode s k).CXperp := hmem1.2 hs1
      rcases fin2_eq_zero_or_one z with rfl | rfl
      · simp only [hy0, hy1, h01, ↓reduceIte, one_mul, zero_add, false_and,
          Finset.prod_const_one, mul_one]
        exact hnorm
      · have hp := prod_fin2_sign (fun a : Fin (3 ^ s) => shorRowBit y a)
        rw [hs1] at hp
        simp only [hy0, hy1, h10, ↓reduceIte, zero_add, true_and]
        rw [hp]
        simp only [h10, ↓reduceIte]
        rw [← hnorm]
        ring
  · have hex : ∃ a₀ : Fin (3 ^ s),
        shorRowSlice y a₀ ≠ 0 ∧ shorRowSlice y a₀ ≠ onesBits k := by
      unfold IsShorRowConstant at hconst
      push Not at hconst
      rcases hconst with ⟨a₀, b₀, hne⟩
      refine ⟨a₀, ?_, ?_⟩
      · intro h0
        have hb0 : shorRowSlice y a₀ b₀ = 0 := congrFun h0 b₀
        have hc0 : shorRowBit y a₀ = 0 := congrFun h0 (shorColZero k)
        exact hne (hb0.trans hc0.symm)
      · intro h1
        have hb1 : shorRowSlice y a₀ b₀ = 1 := congrFun h1 b₀
        have hc1 : shorRowBit y a₀ = 1 := congrFun h1 (shorColZero k)
        exact hne (hb1.trans hc1.symm)
    have hy0 : y ∉ (shorCSSCode s k).CXperp := by
      intro hy
      have hy' : IsShorCXperp y := by simpa [shorCSSCode, shorCXperpFinset] using hy
      exact hconst hy'.1
    have hy1 : y + (shorCSSCode s k).xBar ∉ (shorCSSCode s k).CXperp := by
      intro hy
      have hy' : IsShorCXperp (y + shorXBar s k) := by
        simpa [shorCSSCode, shorCXperpFinset] using hy
      apply hconst
      intro a b
      have h1 := hy'.1 a b
      simp only [shorRowSlice_add, Pi.add_apply, shorRowBit_add] at h1
      have hx1 : shorRowSlice (shorXBar s k) a b = 1 := rfl
      have hx2 : shorRowBit (shorXBar s k) a = 1 := rfl
      rw [hx1, hx2] at h1
      exact add_right_cancel h1
    rcases hex with ⟨a₀, ha0, ha1⟩
    unfold cssLogicalPhase cssLogicalZero cssLogicalOne
    simp only [hy0, hy1, ↓reduceIte, mul_zero, add_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (ghzPhaseVec_eq_zero_of_not_const z ha0 ha1)

end

end TruthMines.Results.FaultTolerantVerifierBarrier
