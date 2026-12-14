module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TruthMines.Core.Algebra.RealClosed.ArtinSchreierAndRolle
public import TruthMines.Core.Algebra.RealClosed.QuantifierElimination
public import TruthMines.Core.Optimization.OrderedFieldRAM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Symbolic Unrolling and Universal Ordered-Field Transfer for `OrderedFieldRAM`

Implements the model-theoretic ordered-field transfer mechanism (`lp.tex` §2.4 "Ordered fields",
`quadratic.tex` §6.3) connecting `ℝ`, real closed ordered fields `R` (`IsRealClosed R`), and
arbitrary ordered fields `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):

1. **Determinant-Minor Characterization of `Matrix.rank` (`le_rank_iff_exists_submatrix_det_ne_zero`)**:
   Over every field `K`, an `m × d` matrix `A` satisfies `r ≤ A.rank` if and only if there exist
   `rows : Fin r → Fin m` and `cols : Fin r → Fin d` with `(A.submatrix rows cols).det ≠ 0`. This
   turns rank bounds such as `|supp(y)| ≤ A.rank + 1` into finite quantifier-free polynomial
   conditions in the matrix entries.
2. **Iterated First-Order Quantifier & Connective Combinators (`OrderedRingFormula`)**:
   Finite conjunctions and disjunctions (`conjList`, `disjList`), full universal closure
   (`forallAll`), and vector existential/universal blocks (`iterEx`, `iterAll` over `pushEnv`).
3. **Positive-Denominator Symbolic Rational Expressions (`SymFrac n`)**:
   Pairs `(num, den : MvPolynomial (Fin n) ℤ)` maintaining `0 < mvEvalInt x den` on every non-faulting
   execution path (using `SymFrac.divPos f g = (f.num * g.den * g.num) / (f.den * g.num²)` so
   guarded division preserves strict denominator positivity without extra sign branching).
4. **Bounded-Step Symbolic Execution Tree (`SymTree n`, `unrollProgram`) and Tarski Transfer
   (`treeAccepts_unrollProgram_iff`, `orderedFieldRAM_semantic_transfer_real_to_realClosed`)**:
   For fixed `dims : List Nat`, input length `n : Nat`, and step bound `B : Nat`, unrolls any
   `OrderedFieldRAM.Program` `p` into a finite decision tree over `OrderedRingFormula n` whose
   satisfaction over *every* ordered field `F` is equivalent to the existence of a halting `Trace`
   of length `k ≤ B` satisfying the target output contract, and transfers universal `≤ B`-step
   correctness bi-directionally between `ℝ` and every real closed ordered field `R`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Optimization.OrderedFieldRAMTransfer

open Matrix TruthMines.Core.Algebra.RealClosed TruthMines.Core.Optimization.OrderedFieldRAM
open scoped BigOperators Matrix

/-! ## Section 1: Determinant-Minor Characterization of `Matrix.rank` -/

section RankMinors

/-- Every matrix `M : Matrix (Fin p) (Fin q) K` over a field `K` with `r ≤ M.rank` admits `r`
linearly independent selected rows `rows : Fin r → Fin p`. -/
theorem exists_rows_full_rank {K : Type*} [Field K] {p q r : Nat}
    (M : Matrix (Fin p) (Fin q) K) (hr : r ≤ M.rank) :
    ∃ rows : Fin r → Fin p,
      LinearIndependent K (M.submatrix rows id).row ∧
      (M.submatrix rows id).rank = r := by
  classical
  obtain ⟨b, hb_sub, hb_span, hli⟩ := exists_linearIndependent K (Set.range M.row)
  have hfin_b : Finite b := ((Set.finite_range M.row).subset hb_sub).to_subtype
  let _ : Fintype b := Fintype.ofFinite b
  have hcard_b : Fintype.card b = M.rank := by
    have h1 : Fintype.card b = (Set.range ((↑) : b → Fin q → K)).finrank K :=
      linearIndependent_iff_card_eq_finrank_span.mp hli
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at h1
    rw [h1, Set.finrank, hb_span, M.rank_eq_finrank_span_row]
  have hr_b : r ≤ Fintype.card b := hcard_b ▸ hr
  choose idx hidx using fun x : b => hb_sub x.property
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let emb : Fin r → b := fun i => e (Fin.castLE hr_b i)
  have hemb_inj : Function.Injective emb :=
    e.injective.comp (Fin.castLE_injective hr_b)
  let rows : Fin r → Fin p := fun i => idx (emb i)
  have hrow_eq : (M.submatrix rows id).row = (fun x : b => x.val) ∘ emb := by
    funext i j
    exact congrFun (hidx (emb i)) j
  have hli_rows : LinearIndependent K (M.submatrix rows id).row := by
    rw [hrow_eq]
    exact hli.comp emb hemb_inj
  refine ⟨rows, hli_rows, ?_⟩
  rw [hli_rows.rank_matrix, Fintype.card_fin]

/-- **Determinant-Minor Characterization of `Matrix.rank`**:
Over any field `K`, `r ≤ A.rank` holds if and only if `A` has an `r × r` submatrix with nonzero
determinant. -/
theorem le_rank_iff_exists_submatrix_det_ne_zero {K : Type*} [Field K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (r : Nat) :
    r ≤ A.rank ↔
      ∃ (rows : Fin r → Fin m) (cols : Fin r → Fin d),
        (A.submatrix rows cols).det ≠ 0 := by
  constructor
  · intro hr
    obtain ⟨rows, _, hrank1⟩ := exists_rows_full_rank A hr
    have hrank1T : r ≤ (A.submatrix rows id)ᵀ.rank := by
      rw [Matrix.rank_transpose, hrank1]
    obtain ⟨cols, hli_cols, _⟩ := exists_rows_full_rank (A.submatrix rows id)ᵀ hrank1T
    have hsub_eq : ((A.submatrix rows id)ᵀ).submatrix cols id = (A.submatrix rows cols)ᵀ := rfl
    rw [hsub_eq] at hli_cols
    refine ⟨rows, cols, ?_⟩
    intro hdet0
    have hdetT0 : (A.submatrix rows cols)ᵀ.det = 0 := by
      rw [Matrix.det_transpose, hdet0]
    obtain ⟨v, hvnz, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetT0
    have hinj : Function.Injective (A.submatrix rows cols)ᵀ.vecMul :=
      (A.submatrix rows cols)ᵀ.vecMul_injective_iff.mpr hli_cols
    apply hvnz
    apply hinj
    change v ᵥ* (A.submatrix rows cols)ᵀ = 0 ᵥ* (A.submatrix rows cols)ᵀ
    rw [hv0, Matrix.zero_vecMul]
  · rintro ⟨rows, cols, hdet⟩
    calc r
        = (A.submatrix rows cols).rank := by
          rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
      _ ≤ A.rank := Matrix.rank_submatrix_le A rows cols

end RankMinors

/-! ## Section 2: Iterated First-Order Combinators on `OrderedRingFormula` -/

section FormulaCombinators

universe u

theorem mvEvalInt_rename {R : Type u} [Field R] {m n : ℕ}
    (f : Fin m → Fin n) (env : Fin n → R) (p : MvPolynomial (Fin m) ℤ) :
    mvEvalInt env (MvPolynomial.rename f p) = mvEvalInt (env ∘ f) p := by
  let lhs : MvPolynomial (Fin m) ℤ →+* R :=
    (mvEvalInt env).comp (MvPolynomial.rename f).toRingHom
  let rhs : MvPolynomial (Fin m) ℤ →+* R := mvEvalInt (env ∘ f)
  change lhs p = rhs p
  suffices lhs = rhs by rw [this]
  apply MvPolynomial.ringHom_ext
  · intro z; simp [lhs, rhs, mvEvalInt]
  · intro i; simp [lhs, rhs, mvEvalInt]

/-- Finite conjunction of a list of first-order formulas. -/
def conjList {n : ℕ} : List (OrderedRingFormula n) → OrderedRingFormula n
  | [] => .tru
  | φ :: φs => .and φ (conjList φs)

/-- Finite disjunction of a list of first-order formulas. -/
def disjList {n : ℕ} : List (OrderedRingFormula n) → OrderedRingFormula n
  | [] => .fls
  | φ :: φs => .or φ (disjList φs)

theorem holds_conjList_iff (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (φs : List (OrderedRingFormula n)) (x : Fin n → R) :
    (conjList φs).Holds R x ↔ ∀ φ ∈ φs, φ.Holds R x := by
  induction φs with
  | nil => simp [conjList, OrderedRingFormula.Holds]
  | cons φ φs ih =>
    simp only [conjList, OrderedRingFormula.Holds, ih, List.mem_cons, forall_eq_or_imp]

theorem holds_disjList_iff (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (φs : List (OrderedRingFormula n)) (x : Fin n → R) :
    (disjList φs).Holds R x ↔ ∃ φ ∈ φs, φ.Holds R x := by
  induction φs with
  | nil => simp [disjList, OrderedRingFormula.Holds]
  | cons φ φs ih =>
    simp only [disjList, OrderedRingFormula.Holds, ih, List.mem_cons, exists_eq_or_imp]

/-- Universal closure of an `n`-variable formula to a closed sentence `OrderedRingFormula 0`. -/
def forallAll : {n : ℕ} → OrderedRingFormula n → OrderedRingFormula 0
  | 0, φ => φ
  | _ + 1, φ => forallAll (.all φ)

theorem holds_forallAll_iff (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ {n : ℕ} (φ : OrderedRingFormula n),
      (forallAll φ).Holds R Fin.elim0 ↔ ∀ x : Fin n → R, φ.Holds R x
  | 0, φ => by
      dsimp only [forallAll]
      exact ⟨fun h x => by simpa [Subsingleton.elim x Fin.elim0] using h,
        fun h => h Fin.elim0⟩
  | n + 1, φ => by
      dsimp only [forallAll]
      rw [holds_forallAll_iff R (.all φ)]
      dsimp only [OrderedRingFormula.Holds]
      constructor
      · intro h b
        simpa only [Fin.cons_self_tail] using h (Fin.tail b) (b 0)
      · intro h a x
        exact h (Fin.cons x a)

/-- Extend an outer `n`-variable environment `x` by `k` inner quantified variables `y`. -/
def pushEnv {R : Type u} {n : ℕ} (x : Fin n → R) :
    {k : ℕ} → (Fin k → R) → (Fin (n + k) → R)
  | 0, _ => x
  | k + 1, y => Fin.cons (y (Fin.last k)) (pushEnv x (Fin.init y))

/-- Coordinate index of outer variable `i : Fin n` inside `pushEnv x y : Fin (n + k) → R`. -/
def liftOuter {n : ℕ} : (k : ℕ) → Fin n → Fin (n + k)
  | 0, i => i
  | k + 1, i => (liftOuter k i).succ

/-- Coordinate index of inner variable `j : Fin k` inside `pushEnv x y : Fin (n + k) → R`. -/
def liftInner {n : ℕ} : {k : ℕ} → Fin k → Fin (n + k)
  | 0, j => Fin.elim0 j
  | k + 1, j => j.lastCases (0 : Fin ((n + k) + 1)) (fun j₀ : Fin k => (liftInner j₀).succ)

@[simp]
theorem pushEnv_liftOuter {R : Type u} {n : ℕ} (x : Fin n → R) :
    ∀ {k : ℕ} (y : Fin k → R) (i : Fin n),
      pushEnv x y (liftOuter k i) = x i
  | 0, _, _ => rfl
  | _ + 1, y, i => pushEnv_liftOuter x (Fin.init y) i

@[simp]
theorem pushEnv_liftInner {R : Type u} {n : ℕ} (x : Fin n → R) :
    ∀ {k : ℕ} (y : Fin k → R) (j : Fin k),
      pushEnv x y (liftInner j) = y j
  | 0, _, j => Fin.elim0 j
  | k + 1, y, j => by
      refine j.lastCases ?_ (fun j₀ => ?_)
      · simp [pushEnv, liftInner]
      · simp only [pushEnv, liftInner, Fin.lastCases_castSucc, Fin.cons_succ]
        rw [pushEnv_liftInner x (Fin.init y) j₀]
        rfl

/-- Iterated block existential quantification of `k` inner variables. -/
def iterEx {n : ℕ} : (k : ℕ) → OrderedRingFormula (n + k) → OrderedRingFormula n
  | 0, φ => φ
  | k + 1, φ => iterEx k (.ex φ)

/-- Iterated block universal quantification of `k` inner variables. -/
def iterAll {n : ℕ} : (k : ℕ) → OrderedRingFormula (n + k) → OrderedRingFormula n
  | 0, φ => φ
  | k + 1, φ => iterAll k (.all φ)

theorem holds_iterEx_iff (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} :
    ∀ (k : ℕ) (φ : OrderedRingFormula (n + k)) (x : Fin n → R),
      (iterEx k φ).Holds R x ↔ ∃ y : Fin k → R, φ.Holds R (pushEnv x y)
  | 0, φ, x => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | k + 1, φ, x => by
      dsimp only [iterEx]
      rw [holds_iterEx_iff R k (.ex φ) x]
      dsimp only [OrderedRingFormula.Holds]
      constructor
      · rintro ⟨y₀, z, hz⟩
        refine ⟨Fin.snoc y₀ z, ?_⟩
        dsimp only [pushEnv]
        rw [Fin.snoc_last, Fin.init_snoc]
        exact hz
      · rintro ⟨y, hy⟩
        exact ⟨Fin.init y, y (Fin.last k), hy⟩

theorem holds_iterAll_iff (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} :
    ∀ (k : ℕ) (φ : OrderedRingFormula (n + k)) (x : Fin n → R),
      (iterAll k φ).Holds R x ↔ ∀ y : Fin k → R, φ.Holds R (pushEnv x y)
  | 0, φ, x =>
      ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | k + 1, φ, x => by
      dsimp only [iterAll]
      rw [holds_iterAll_iff R k (.all φ) x]
      dsimp only [OrderedRingFormula.Holds]
      constructor
      · intro h y
        exact h (Fin.init y) (y (Fin.last k))
      · intro h y₀ z
        have hy := h (Fin.snoc y₀ z)
        dsimp only [pushEnv] at hy
        rwa [Fin.snoc_last, Fin.init_snoc] at hy

end FormulaCombinators

/-! ## Section 3: Symbolic Rational Expressions with Strictly Positive Denominators (`SymFrac`) -/

section SymFrac

universe u

/-- Formal fraction `num / den` of `n`-variable integer polynomials. -/
structure SymFrac (n : ℕ) where
  num : MvPolynomial (Fin n) ℤ
  den : MvPolynomial (Fin n) ℤ

/-- Evaluate `f : SymFrac n` in an ordered field `R` at `x : Fin n → R`. -/
noncomputable def SymFrac.eval {R : Type u} [Field R] {n : ℕ}
    (x : Fin n → R) (f : SymFrac n) : R :=
  mvEvalInt x f.num / mvEvalInt x f.den

/-- Strictly positive denominator invariant `0 < mvEvalInt x f.den`. -/
def SymFrac.PosDen {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    (x : Fin n → R) (f : SymFrac n) : Prop :=
  0 < mvEvalInt x f.den

noncomputable def SymFrac.zero (n : ℕ) : SymFrac n := ⟨0, 1⟩

noncomputable def SymFrac.one (n : ℕ) : SymFrac n := ⟨1, 1⟩

noncomputable def SymFrac.ofRat (n : ℕ) (q : ℚ) : SymFrac n :=
  ⟨MvPolynomial.C q.num, MvPolynomial.C (q.den : ℤ)⟩

noncomputable def SymFrac.var {n : ℕ} (i : Fin n) : SymFrac n :=
  ⟨MvPolynomial.X i, 1⟩

noncomputable def SymFrac.add {n : ℕ} (f g : SymFrac n) : SymFrac n :=
  ⟨f.num * g.den + g.num * f.den, f.den * g.den⟩

noncomputable def SymFrac.sub {n : ℕ} (f g : SymFrac n) : SymFrac n :=
  ⟨f.num * g.den - g.num * f.den, f.den * g.den⟩

noncomputable def SymFrac.mul {n : ℕ} (f g : SymFrac n) : SymFrac n :=
  ⟨f.num * g.num, f.den * g.den⟩

/-- Guarded symbolic division `(f.num * g.den * g.num) / (f.den * g.num²)`, keeping the denominator
strictly positive whenever `0 < mvEvalInt x f.den` and `mvEvalInt x g.num ≠ 0`. -/
noncomputable def SymFrac.divPos {n : ℕ} (f g : SymFrac n) : SymFrac n :=
  ⟨f.num * g.den * g.num, f.den * (g.num * g.num)⟩

noncomputable def SymFrac.rename {m n : ℕ} (ρ : Fin m → Fin n) (f : SymFrac m) : SymFrac n :=
  ⟨MvPolynomial.rename ρ f.num, MvPolynomial.rename ρ f.den⟩

noncomputable def SymFrac.sumList {n : ℕ} : List (SymFrac n) → SymFrac n
  | [] => SymFrac.zero n
  | f :: fs => SymFrac.add f (SymFrac.sumList fs)

noncomputable def SymFrac.sumFin {n : ℕ} (m : ℕ) (f : Fin m → SymFrac n) : SymFrac n :=
  SymFrac.sumList (List.ofFn f)

section SymFracLemmas

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

theorem SymFrac.posDen_zero (x : Fin n → R) : (SymFrac.zero n).PosDen x := by
  simp [SymFrac.PosDen, SymFrac.zero]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem SymFrac.eval_zero (x : Fin n → R) : (SymFrac.zero n).eval x = 0 := by
  simp [SymFrac.eval, SymFrac.zero]

theorem SymFrac.posDen_one (x : Fin n → R) : (SymFrac.one n).PosDen x := by
  simp [SymFrac.PosDen, SymFrac.one]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem SymFrac.eval_one (x : Fin n → R) : (SymFrac.one n).eval x = 1 := by
  simp [SymFrac.eval, SymFrac.one]

theorem SymFrac.posDen_ofRat (x : Fin n → R) (q : ℚ) : (SymFrac.ofRat n q).PosDen x := by
  have hval : mvEvalInt x (SymFrac.ofRat n q).den = (q.den : R) := by
    simp [SymFrac.ofRat, mvEvalInt]
  rw [SymFrac.PosDen, hval]
  exact Nat.cast_pos.mpr q.pos

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem SymFrac.eval_ofRat (x : Fin n → R) (q : ℚ) : (SymFrac.ofRat n q).eval x = (q : R) := by
  dsimp only [SymFrac.eval, SymFrac.ofRat, mvEvalInt]
  simp [Rat.cast_def]

theorem SymFrac.posDen_var (x : Fin n → R) (i : Fin n) : (SymFrac.var i).PosDen x := by
  simp [SymFrac.PosDen, SymFrac.var]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem SymFrac.eval_var (x : Fin n → R) (i : Fin n) : (SymFrac.var i).eval x = x i := by
  simp [SymFrac.eval, SymFrac.var, mvEvalInt]

theorem SymFrac.posDen_add {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) : (f.add g).PosDen x := by
  dsimp only [SymFrac.PosDen, SymFrac.add]
  rw [map_mul]
  exact mul_pos hf hg

omit [IsStrictOrderedRing R] in
theorem SymFrac.eval_add {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) :
    (f.add g).eval x = f.eval x + g.eval x := by
  have hfd : mvEvalInt x f.den ≠ 0 := hf.ne'
  have hgd : mvEvalInt x g.den ≠ 0 := hg.ne'
  dsimp only [SymFrac.eval, SymFrac.add]
  simp only [map_add, map_mul]
  field_simp

theorem SymFrac.posDen_sub {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) : (f.sub g).PosDen x := by
  dsimp only [SymFrac.PosDen, SymFrac.sub]
  rw [map_mul]
  exact mul_pos hf hg

omit [IsStrictOrderedRing R] in
theorem SymFrac.eval_sub {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  have hfd : mvEvalInt x f.den ≠ 0 := hf.ne'
  have hgd : mvEvalInt x g.den ≠ 0 := hg.ne'
  dsimp only [SymFrac.eval, SymFrac.sub]
  simp only [map_sub, map_mul]
  field_simp

theorem SymFrac.posDen_mul {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) : (f.mul g).PosDen x := by
  dsimp only [SymFrac.PosDen, SymFrac.mul]
  rw [map_mul]
  exact mul_pos hf hg

omit [IsStrictOrderedRing R] in
theorem SymFrac.eval_mul {x : Fin n → R} {f g : SymFrac n}
    (_hf : f.PosDen x) (_hg : g.PosDen x) :
    (f.mul g).eval x = f.eval x * g.eval x := by
  dsimp only [SymFrac.eval, SymFrac.mul]
  simp only [map_mul]
  exact (div_mul_div_comm (mvEvalInt x f.num) (mvEvalInt x f.den)
    (mvEvalInt x g.num) (mvEvalInt x g.den)).symm

omit [IsStrictOrderedRing R] in
theorem SymFrac.eval_eq_zero_iff {x : Fin n → R} {f : SymFrac n} (hf : f.PosDen x) :
    f.eval x = 0 ↔ mvEvalInt x f.num = 0 := by
  dsimp only [SymFrac.eval]
  exact div_eq_zero_iff.trans (or_iff_left hf.ne')

theorem SymFrac.posDen_divPos {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hgnz : mvEvalInt x g.num ≠ 0) :
    (f.divPos g).PosDen x := by
  dsimp only [SymFrac.PosDen, SymFrac.divPos]
  simp only [map_mul]
  exact mul_pos hf (mul_self_pos.mpr hgnz)

omit [IsStrictOrderedRing R] in
theorem SymFrac.eval_divPos {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) (hgnz : mvEvalInt x g.num ≠ 0) :
    (f.divPos g).eval x = f.eval x / g.eval x := by
  have hfd : mvEvalInt x f.den ≠ 0 := hf.ne'
  have hgd : mvEvalInt x g.den ≠ 0 := hg.ne'
  dsimp only [SymFrac.eval, SymFrac.divPos]
  simp only [map_mul]
  field_simp

omit [IsStrictOrderedRing R] in
theorem SymFrac.posDen_rename {m : ℕ} (ρ : Fin m → Fin n) (x : Fin n → R) (f : SymFrac m)
    (hf : f.PosDen (x ∘ ρ)) : (f.rename ρ).PosDen x := by
  dsimp only [SymFrac.PosDen, SymFrac.rename]
  rw [mvEvalInt_rename]
  exact hf

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem SymFrac.eval_rename {m : ℕ} (ρ : Fin m → Fin n) (x : Fin n → R) (f : SymFrac m) :
    (f.rename ρ).eval x = f.eval (x ∘ ρ) := by
  dsimp only [SymFrac.eval, SymFrac.rename]
  rw [mvEvalInt_rename, mvEvalInt_rename]

theorem SymFrac.posDen_sumList (x : Fin n → R) :
    ∀ (fs : List (SymFrac n)), (∀ f ∈ fs, f.PosDen x) → (SymFrac.sumList fs).PosDen x
  | [], _ => SymFrac.posDen_zero x
  | f :: fs, h =>
      SymFrac.posDen_add (h f (List.mem_cons_self ..))
        (SymFrac.posDen_sumList x fs fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem SymFrac.eval_sumList (x : Fin n → R) :
    ∀ (fs : List (SymFrac n)),
      (∀ f ∈ fs, f.PosDen x) →
      (SymFrac.sumList fs).eval x = (fs.map (SymFrac.eval x)).sum
  | [], _ => by simp [SymFrac.sumList]
  | f :: fs, h => by
      have hf := h f (List.mem_cons_self ..)
      have hfs : ∀ g ∈ fs, g.PosDen x := fun g hg => h g (List.mem_cons_of_mem _ hg)
      simp only [SymFrac.sumList, List.map_cons, List.sum_cons]
      rw [SymFrac.eval_add hf (SymFrac.posDen_sumList x fs hfs), SymFrac.eval_sumList x fs hfs]

theorem SymFrac.posDen_sumFin (x : Fin n → R) (m : ℕ) (f : Fin m → SymFrac n)
    (hf : ∀ i : Fin m, (f i).PosDen x) :
    (SymFrac.sumFin m f).PosDen x := by
  apply SymFrac.posDen_sumList
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact hf i

theorem SymFrac.eval_sumFin (x : Fin n → R) (m : ℕ) (f : Fin m → SymFrac n)
    (hf : ∀ i : Fin m, (f i).PosDen x) :
    (SymFrac.sumFin m f).eval x = ∑ i : Fin m, (f i).eval x := by
  dsimp only [SymFrac.sumFin]
  rw [SymFrac.eval_sumList x _ (fun g hg => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hf i)]
  rw [List.map_ofFn, Fin.sum_ofFn]
  rfl

/-- Quantifier-free formula asserting `f.eval x = g.eval x` (under positive denominators). -/
noncomputable def SymFrac.eqFormula (f g : SymFrac n) : OrderedRingFormula n :=
  .eqZero (f.num * g.den - g.num * f.den)

/-- Quantifier-free formula asserting `f.eval x ≠ g.eval x` (under positive denominators). -/
noncomputable def SymFrac.neFormula (f g : SymFrac n) : OrderedRingFormula n :=
  .not (SymFrac.eqFormula f g)

/-- Quantifier-free formula asserting `f.eval x < g.eval x` (under positive denominators). -/
noncomputable def SymFrac.ltFormula (f g : SymFrac n) : OrderedRingFormula n :=
  .pos (g.num * f.den - f.num * g.den)

/-- Quantifier-free formula asserting `f.eval x ≤ g.eval x` (under positive denominators). -/
noncomputable def SymFrac.leFormula (f g : SymFrac n) : OrderedRingFormula n :=
  .not (SymFrac.ltFormula g f)

theorem SymFrac.holds_eqFormula_iff {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) :
    (SymFrac.eqFormula f g).Holds R x ↔ f.eval x = g.eval x := by
  dsimp only [SymFrac.eqFormula, OrderedRingFormula.Holds]
  have hz := SymFrac.eval_eq_zero_iff (SymFrac.posDen_sub hf hg)
  rw [SymFrac.eval_sub hf hg, sub_eq_zero] at hz
  exact hz.symm

theorem SymFrac.holds_neFormula_iff {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) :
    (SymFrac.neFormula f g).Holds R x ↔ f.eval x ≠ g.eval x := by
  dsimp only [SymFrac.neFormula, OrderedRingFormula.Holds]
  rw [SymFrac.holds_eqFormula_iff hf hg]

theorem SymFrac.holds_ltFormula_iff {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) :
    (SymFrac.ltFormula f g).Holds R x ↔ f.eval x < g.eval x := by
  dsimp only [SymFrac.ltFormula, OrderedRingFormula.Holds]
  have hsub := SymFrac.eval_sub hg hf
  have hpd : 0 < mvEvalInt x (g.den * f.den) := SymFrac.posDen_sub hg hf
  have hdiv : 0 < (g.sub f).eval x ↔ 0 < mvEvalInt x (g.num * f.den - f.num * g.den) :=
    div_pos_iff_of_pos_right hpd
  rw [← hdiv, hsub, sub_pos]

theorem SymFrac.holds_leFormula_iff {x : Fin n → R} {f g : SymFrac n}
    (hf : f.PosDen x) (hg : g.PosDen x) :
    (SymFrac.leFormula f g).Holds R x ↔ f.eval x ≤ g.eval x := by
  dsimp only [SymFrac.leFormula, OrderedRingFormula.Holds]
  rw [SymFrac.holds_ltFormula_iff hg hf, not_lt]

end SymFracLemmas

end SymFrac

/-! ## Section 4: Bounded-Step Symbolic Unrolling of `OrderedFieldRAM` and Tarski Transfer -/

section SymbolicRAM

universe u

/-- Symbolic machine configuration with `n`-variable formal-fraction data registers and concrete
natural-number `pc`, `index`, and `output`. -/
structure SymState (n : ℕ) where
  pc : Nat
  data : Nat → SymFrac n
  index : Nat → Nat
  output : Option Nat

def SymState.putData {n : ℕ} (s : SymState n) (dst : Nat) (val : SymFrac n) : SymState n :=
  { s with pc := s.pc + 1, data := Function.update s.data dst val }

def SymState.putIndex {n : ℕ} (s : SymState n) (dst val : Nat) : SymState n :=
  { s with pc := s.pc + 1, index := Function.update s.index dst val }

def SymState.setPC {n : ℕ} (s : SymState n) (pc' : Nat) : SymState n :=
  { s with pc := pc' }

def SymState.setOutput {n : ℕ} (s : SymState n) (out : Option Nat) : SymState n :=
  { s with output := out }

/-- Initial symbolic configuration matching `OrderedFieldRAM.start dims (List.ofFn x)`. -/
noncomputable def initSymState (dims : List Nat) (n : ℕ) : SymState n where
  pc := 0
  data i := if h : i < n then SymFrac.var ⟨i, h⟩ else SymFrac.zero n
  index i := dims[i]?.getD 0
  output := none

/-- Exact register-by-register correspondence between `s : SymState n` and `st : State R` at input
`x : Fin n → R`, including strict positivity of all register denominators. -/
structure SymState.Matches {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    (x : Fin n → R) (s : SymState n) (st : State R) : Prop where
  pc_eq : st.pc = s.pc
  index_eq : st.index = s.index
  output_eq : st.output = s.output
  posDen : ∀ r : Nat, (s.data r).PosDen x
  data_eq : ∀ r : Nat, st.data r = (s.data r).eval x

theorem initSymState_matches {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (dims : List Nat) {n : ℕ} (x : Fin n → R) :
    SymState.Matches x (initSymState dims n) (start dims (List.ofFn x)) where
  pc_eq := rfl
  index_eq := rfl
  output_eq := rfl
  posDen r := by
    dsimp only [initSymState]
    by_cases h : r < n
    · rw [dite_eq_left h]; exact SymFrac.posDen_var x ⟨r, h⟩
    · rw [dite_eq_right h]; exact SymFrac.posDen_zero x
  data_eq r := by
    dsimp only [initSymState, start]
    by_cases h : r < n
    · rw [dite_eq_left h, SymFrac.eval_var]
      have hlen : r < (List.ofFn x).length := by simpa using h
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
    · rw [dite_eq_right h, SymFrac.eval_zero]
      have hlen : (List.ofFn x).length ≤ r := by simpa using Nat.le_of_not_lt h
      rw [List.getElem?_eq_none hlen, Option.getD_none]

theorem SymState.Matches.putData {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    {x : Fin n → R} {s : SymState n} {st : State R}
    (hm : SymState.Matches x s st) (dst : Nat) (val : SymFrac n) (v : R)
    (hpd : val.PosDen x) (hval : v = val.eval x) :
    SymState.Matches x (s.putData dst val) (st.putData dst v) where
  pc_eq := by simp [SymState.putData, State.putData, hm.pc_eq]
  index_eq := hm.index_eq
  output_eq := hm.output_eq
  posDen r := by
    dsimp only [SymState.putData]
    by_cases hr : r = dst
    · subst hr; simpa using hpd
    · simpa [Function.update_of_ne hr] using hm.posDen r
  data_eq r := by
    dsimp only [SymState.putData, State.putData]
    by_cases hr : r = dst
    · subst hr; simpa using hval
    · simp [Function.update_of_ne hr, hm.data_eq r]

theorem SymState.Matches.putIndex {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    {x : Fin n → R} {s : SymState n} {st : State R}
    (hm : SymState.Matches x s st) (dst val : Nat) :
    SymState.Matches x (s.putIndex dst val) (st.putIndex dst val) where
  pc_eq := by simp [SymState.putIndex, State.putIndex, hm.pc_eq]
  index_eq := by simp [SymState.putIndex, State.putIndex, hm.index_eq]
  output_eq := hm.output_eq
  posDen := hm.posDen
  data_eq := hm.data_eq

theorem SymState.Matches.setPC {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    {x : Fin n → R} {s : SymState n} {st : State R}
    (hm : SymState.Matches x s st) (pc' : Nat) :
    SymState.Matches x (s.setPC pc') { st with pc := pc' } :=
  ⟨rfl, hm.index_eq, hm.output_eq, hm.posDen, hm.data_eq⟩

theorem SymState.Matches.setOutput {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    {x : Fin n → R} {s : SymState n} {st : State R}
    (hm : SymState.Matches x s st) (out : Option Nat) :
    SymState.Matches x (s.setOutput out) { st with output := out } :=
  ⟨hm.pc_eq, hm.index_eq, rfl, hm.posDen, hm.data_eq⟩

/-- Finite symbolic decision tree obtained by unrolling an `OrderedFieldRAM.Program` for at most
`B` steps. -/
inductive SymTree (n : ℕ) : Type where
  | halted (s : SymState n) (tag : Nat) : SymTree n
  | fault : SymTree n
  | timeout : SymTree n
  | guardNonzero (p : MvPolynomial (Fin n) ℤ) (cont : SymTree n) : SymTree n
  | branchPos (p : MvPolynomial (Fin n) ℤ) (yes no : SymTree n) : SymTree n

/-- Unroll `p : Program` symbolically for up to `B` steps from symbolic state `s`. -/
noncomputable def unrollProgram {n : ℕ} (p : Program) : Nat → SymState n → SymTree n
  | B, s =>
      match s.output with
      | some tag => .halted s tag
      | none =>
          match B with
          | 0 => .timeout
          | B' + 1 =>
              match p[s.pc]? with
              | none => .fault
              | some instr =>
                  match instr with
                  | .const dst q =>
                      unrollProgram p B' (s.putData dst (SymFrac.ofRat n q))
                  | .copy dst src =>
                      unrollProgram p B' (s.putData dst (s.data src))
                  | .add dst a b =>
                      unrollProgram p B' (s.putData dst (SymFrac.add (s.data a) (s.data b)))
                  | .sub dst a b =>
                      unrollProgram p B' (s.putData dst (SymFrac.sub (s.data a) (s.data b)))
                  | .mul dst a b =>
                      unrollProgram p B' (s.putData dst (SymFrac.mul (s.data a) (s.data b)))
                  | .div dst a b =>
                      .guardNonzero (s.data b).num
                        (unrollProgram p B'
                          (s.putData dst (SymFrac.divPos (s.data a) (s.data b))))
                  | .load dst addr =>
                      unrollProgram p B' (s.putData dst (s.data (s.index addr)))
                  | .store addr src =>
                      unrollProgram p B' (s.putData (s.index addr) (s.data src))
                  | .addrConst dst val =>
                      unrollProgram p B' (s.putIndex dst val)
                  | .addrCopy dst src =>
                      unrollProgram p B' (s.putIndex dst (s.index src))
                  | .incr dst src =>
                      unrollProgram p B' (s.putIndex dst (s.index src + 1))
                  | .decr dst src =>
                      unrollProgram p B' (s.putIndex dst (s.index src - 1))
                  | .addrLoad dst addr =>
                      unrollProgram p B' (s.putIndex dst (s.index (s.index addr)))
                  | .addrStore addr src =>
                      unrollProgram p B' (s.putIndex (s.index addr) (s.index src))
                  | .branchLT a b yes no =>
                      .branchPos ((s.data b).num * (s.data a).den - (s.data a).num * (s.data b).den)
                        (unrollProgram p B' (s.setPC yes))
                        (unrollProgram p B' (s.setPC no))
                  | .branchAddrLT a b yes no =>
                      unrollProgram p B' (s.setPC (if s.index a < s.index b then yes else no))
                  | .jump target =>
                      unrollProgram p B' (s.setPC target)
                  | .halt tag =>
                      unrollProgram p B' (s.setOutput (some tag))

/-- Compile a `SymTree n` and a leaf postcondition `PostSym : SymState n → Nat → OrderedRingFormula n`
into a single first-order formula `OrderedRingFormula n`. -/
def TreeAccepts {n : ℕ} (PostSym : SymState n → Nat → OrderedRingFormula n) :
    SymTree n → OrderedRingFormula n
  | .halted s tag => PostSym s tag
  | .fault => .fls
  | .timeout => .fls
  | .guardNonzero p cont => .and (.not (.eqZero p)) (TreeAccepts PostSym cont)
  | .branchPos p yes no =>
      .and (.imp (.pos p) (TreeAccepts PostSym yes))
        (.imp (.not (.pos p)) (TreeAccepts PostSym no))

private theorem exists_trace_step_iff {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : Program) {st : State R} (hnone : st.output = none) (B : Nat)
    {Post : State R → Prop} (hpost_halted : ∀ z : State R, Post z → z.output ≠ none) :
    (∃ (k : Nat) (tr : Fin (k + 1) → State R),
      Trace p st k tr ∧ k ≤ B + 1 ∧ Post (tr (Fin.last k))) ↔
    ∃ st₁ : State R, step p st = some st₁ ∧
      ∃ (k' : Nat) (tr' : Fin (k' + 1) → State R),
        Trace p st₁ k' tr' ∧ k' ≤ B ∧ Post (tr' (Fin.last k')) := by
  constructor
  · rintro ⟨k, tr, ⟨htr0, htrS⟩, hkB, hpost⟩
    cases k with
    | zero =>
      exfalso
      change Post (tr 0) at hpost
      rw [htr0] at hpost
      exact hpost_halted st hpost hnone
    | succ k' =>
      refine ⟨tr 1, ?_, k', fun i => tr i.succ, ⟨rfl, fun i => htrS i.succ⟩, by omega, ?_⟩
      · have h0 := htrS 0
        change step p (tr 0) = some (tr 1) at h0
        rwa [htr0] at h0
      · simpa using hpost
  · rintro ⟨st₁, hstep0, k', tr', ⟨htr'0, htr'S⟩, hk'B, hpost'⟩
    let tr : Fin (k' + 2) → State R := Fin.cases st tr'
    refine ⟨k' + 1, tr, ⟨rfl, fun i => ?_⟩, by omega, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · change step p st = some (tr' 0)
        rw [htr'0]
        exact hstep0
      · simpa [tr] using htr'S j
    · simpa [tr, Fin.last] using hpost'

/-- **Exact Faithfulness of Symbolic `OrderedFieldRAM` Unrolling (`treeAccepts_unrollProgram_iff`)**:
Over *every* ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`), the compiled
first-order formula `TreeAccepts PostSym (unrollProgram p B s)` holds at `x` if and only if `p`
admits a legal trace of length `k ≤ B` from `st` reaching a halted state satisfying `Post`. -/
theorem treeAccepts_unrollProgram_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (p : Program) (x : Fin n → R)
    (PostSym : SymState n → Nat → OrderedRingFormula n)
    (Post : State R → Prop)
    (hpost_halted : ∀ z : State R, Post z → z.output ≠ none)
    (hpost_spec : ∀ (s' : SymState n) (tag : ℕ) (st' : State R),
      s'.output = some tag → SymState.Matches x s' st' →
      ((PostSym s' tag).Holds R x ↔ Post st')) :
    ∀ (B : Nat) {s : SymState n} {st : State R},
      SymState.Matches x s st →
      ((TreeAccepts PostSym (unrollProgram p B s)).Holds R x ↔
        ∃ (k : Nat) (tr : Fin (k + 1) → State R),
          Trace p st k tr ∧ k ≤ B ∧ Post (tr (Fin.last k))) := by
  intro B
  induction B with
  | zero =>
    intro s st hm
    unfold unrollProgram
    cases hout : s.output with
    | some tag =>
      dsimp only [TreeAccepts]
      rw [hpost_spec s tag st hout hm]
      constructor
      · intro hpost
        exact ⟨0, fun _ => st, ⟨rfl, fun i => Fin.elim0 i⟩, le_rfl, hpost⟩
      · rintro ⟨k, tr, ⟨htr0, _⟩, hk0, hpost⟩
        have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst hk
        change Post (tr 0) at hpost
        rwa [htr0] at hpost
    | none =>
      dsimp only [TreeAccepts, OrderedRingFormula.Holds]
      constructor
      · intro h; exact False.elim h
      · rintro ⟨k, tr, ⟨htr0, _⟩, hk0, hpost⟩
        have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst hk
        have hst_out : st.output = none := hm.output_eq.trans hout
        change Post (tr 0) at hpost
        rw [htr0] at hpost
        exact hpost_halted st hpost hst_out
  | succ B' ih =>
    intro s st hm
    rw [unrollProgram]
    cases hout : s.output with
    | some tag =>
      dsimp only [TreeAccepts]
      rw [hpost_spec s tag st hout hm]
      constructor
      · intro hpost
        exact ⟨0, fun _ => st, ⟨rfl, fun i => Fin.elim0 i⟩, Nat.zero_le _, hpost⟩
      · rintro ⟨k, tr, ⟨htr0, htrS⟩, _, hpost⟩
        cases k with
        | zero =>
          change Post (tr 0) at hpost
          rwa [htr0] at hpost
        | succ k' =>
          exfalso
          have hstep0 := htrS 0
          change step p (tr 0) = _ at hstep0
          rw [htr0] at hstep0
          have hst_out : st.output = some tag := hm.output_eq.trans hout
          simp [step, hst_out] at hstep0
    | none =>
      have hst_out : st.output = none := hm.output_eq.trans hout
      rw [exists_trace_step_iff p hst_out B' hpost_halted]
      cases hpc : p[s.pc]? with
      | none =>
        dsimp only [TreeAccepts, OrderedRingFormula.Holds]
        have hstep_none : step p st = none := by
          simp [step, hst_out, hm.pc_eq, hpc]
        simp [hstep_none]
      | some instr =>
        have hstep_eq : step p st = execInstr instr st := by
          simp [step, hst_out, hm.pc_eq, hpc]
        rw [hstep_eq]
        cases instr with
        | const dst q =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.putData dst (SymFrac.ofRat n q) (q : R)
            (SymFrac.posDen_ofRat x q) (SymFrac.eval_ofRat x q).symm)
        | copy dst src =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.putData dst (s.data src) (st.data src)
            (hm.posDen src) (hm.data_eq src))
        | add dst a b =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.putData dst (SymFrac.add (s.data a) (s.data b))
            (st.data a + st.data b)
            (SymFrac.posDen_add (hm.posDen a) (hm.posDen b))
            (by rw [hm.data_eq a, hm.data_eq b, SymFrac.eval_add (hm.posDen a) (hm.posDen b)]))
        | sub dst a b =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.putData dst (SymFrac.sub (s.data a) (s.data b))
            (st.data a - st.data b)
            (SymFrac.posDen_sub (hm.posDen a) (hm.posDen b))
            (by rw [hm.data_eq a, hm.data_eq b, SymFrac.eval_sub (hm.posDen a) (hm.posDen b)]))
        | mul dst a b =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.putData dst (SymFrac.mul (s.data a) (s.data b))
            (st.data a * st.data b)
            (SymFrac.posDen_mul (hm.posDen a) (hm.posDen b))
            (by rw [hm.data_eq a, hm.data_eq b, SymFrac.eval_mul (hm.posDen a) (hm.posDen b)]))
        | div dst a b =>
          dsimp only [TreeAccepts, OrderedRingFormula.Holds, execInstr]
          have hzb : st.data b = 0 ↔ mvEvalInt x (s.data b).num = 0 := by
            rw [hm.data_eq b, SymFrac.eval_eq_zero_iff (hm.posDen b)]
          by_cases hnum0 : mvEvalInt x (s.data b).num = 0
          · have hstb0 : st.data b = 0 := hzb.mpr hnum0
            simp [hnum0, hstb0]
          · have hstbnz : st.data b ≠ 0 := fun h0 => hnum0 (hzb.mp h0)
            rw [ite_eq_right hstbnz]
            simp only [hnum0, not_false_eq_true, true_and, Option.some.injEq, exists_eq_left']
            exact ih (hm.putData dst (SymFrac.divPos (s.data a) (s.data b))
              (st.data a / st.data b)
              (SymFrac.posDen_divPos (hm.posDen a) hnum0)
              (by rw [hm.data_eq a, hm.data_eq b,
                SymFrac.eval_divPos (hm.posDen a) (hm.posDen b) hnum0]))
        | load dst addr =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hidx : st.index addr = s.index addr := congrFun hm.index_eq addr
          rw [hidx]
          exact ih (hm.putData dst (s.data (s.index addr)) (st.data (s.index addr))
            (hm.posDen _) (hm.data_eq _))
        | store addr src =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hidx : st.index addr = s.index addr := congrFun hm.index_eq addr
          rw [hidx]
          exact ih (hm.putData (s.index addr) (s.data src) (st.data src)
            (hm.posDen src) (hm.data_eq src))
        | addrConst dst val =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.putIndex dst val)
        | addrCopy dst src =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hidx : st.index src = s.index src := congrFun hm.index_eq src
          rw [hidx]
          exact ih (hm.putIndex dst (s.index src))
        | incr dst src =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hidx : st.index src = s.index src := congrFun hm.index_eq src
          rw [hidx]
          exact ih (hm.putIndex dst (s.index src + 1))
        | decr dst src =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hidx : st.index src = s.index src := congrFun hm.index_eq src
          rw [hidx]
          exact ih (hm.putIndex dst (s.index src - 1))
        | addrLoad dst addr =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hidx : st.index (st.index addr) = s.index (s.index addr) := by
            rw [hm.index_eq]
          rw [hidx]
          exact ih (hm.putIndex dst (s.index (s.index addr)))
        | addrStore addr src =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have h1 : st.index addr = s.index addr := congrFun hm.index_eq addr
          have h2 : st.index src = s.index src := congrFun hm.index_eq src
          rw [h1, h2]
          exact ih (hm.putIndex (s.index addr) (s.index src))
        | branchLT a b yes no =>
          dsimp only [TreeAccepts, OrderedRingFormula.Holds, execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have hlt_iff :
              0 < mvEvalInt x ((s.data b).num * (s.data a).den - (s.data a).num * (s.data b).den) ↔
                st.data a < st.data b := by
            rw [hm.data_eq a, hm.data_eq b]
            exact SymFrac.holds_ltFormula_iff (R := R) (hm.posDen a) (hm.posDen b)
          by_cases hlt : st.data a < st.data b
          · have hpos :
                0 < mvEvalInt x
                  ((s.data b).num * (s.data a).den - (s.data a).num * (s.data b).den) :=
              hlt_iff.mpr hlt
            rw [ite_eq_left hlt, ← ih (hm.setPC yes)]
            exact ⟨fun h => h.1 hpos, fun h => ⟨fun _ => h, fun hnot => (hnot hpos).elim⟩⟩
          · have hnotpos :
                ¬ 0 < mvEvalInt x
                  ((s.data b).num * (s.data a).den - (s.data a).num * (s.data b).den) :=
              fun hpos => hlt (hlt_iff.mp hpos)
            rw [ite_eq_right hlt, ← ih (hm.setPC no)]
            exact ⟨fun h => h.2 hnotpos, fun h => ⟨fun hpos => (hnotpos hpos).elim, fun _ => h⟩⟩
        | branchAddrLT a b yes no =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          have h1 : st.index a = s.index a := congrFun hm.index_eq a
          have h2 : st.index b = s.index b := congrFun hm.index_eq b
          rw [h1, h2]
          exact ih (hm.setPC (if s.index a < s.index b then yes else no))
        | jump target =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.setPC target)
        | halt tag =>
          dsimp only [execInstr]
          simp only [Option.some.injEq, exists_eq_left']
          exact ih (hm.setOutput (some tag))

/-- **First-Order `OrderedFieldRAM` Transfer Principle (`ℝ ↔ IsRealClosed R`)**:
Universal `≤ B`-step acceptance of `unrollProgram p B (initSymState dims n)` under any first-order
precondition `Pre` and halted-state postcondition `PostSym` holds over a real closed ordered field
`R` if and only if it holds over `ℝ`. -/
theorem orderedFieldRAM_transfer_real_to_realClosed
    (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p : Program) (dims : List Nat) (n B : Nat)
    (Pre : OrderedRingFormula n)
    (PostSym : SymState n → Nat → OrderedRingFormula n) :
    (∀ x : Fin n → R,
      Pre.Holds R x →
      (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))).Holds R x) ↔
    (∀ x : Fin n → ℝ,
      Pre.Holds ℝ x →
      (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))).Holds ℝ x) := by
  let sentence : OrderedRingFormula 0 :=
    forallAll (.imp Pre (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))))
  have hR :
      sentence.Holds R Fin.elim0 ↔
        ∀ x : Fin n → R,
          Pre.Holds R x →
          (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))).Holds R x :=
    holds_forallAll_iff R _
  have hReal :
      sentence.Holds ℝ Fin.elim0 ↔
        ∀ x : Fin n → ℝ,
          Pre.Holds ℝ x →
          (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))).Holds ℝ x :=
    holds_forallAll_iff ℝ _
  rw [← hR, ← hReal]
  exact OrderedRingFormula.holds_zero_iff_real R sentence

/-- **Semantic `OrderedFieldRAM` Transfer Principle (`ℝ ↔ IsRealClosed R`)**:
Whenever semantic preconditions `PreR` / `PreReal` and halting output contracts `PostR` / `PostReal`
are defined by a shared `(Pre, PostSym)` pair in `OrderedRingFormula n`, `≤ B`-step solvability by
`p` transfers bi-directionally between `ℝ` and any real closed ordered field `R`. -/
theorem orderedFieldRAM_semantic_transfer_real_to_realClosed
    (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p : Program) (dims : List Nat) (n B : Nat)
    (Pre : OrderedRingFormula n)
    (PostSym : SymState n → Nat → OrderedRingFormula n)
    (PreR : (Fin n → R) → Prop) (PreReal : (Fin n → ℝ) → Prop)
    (PostR : (Fin n → R) → State R → Prop) (PostReal : (Fin n → ℝ) → State ℝ → Prop)
    (hpreR : ∀ x : Fin n → R, Pre.Holds R x ↔ PreR x)
    (hpreReal : ∀ x : Fin n → ℝ, Pre.Holds ℝ x ↔ PreReal x)
    (hpostR_halted : ∀ (x : Fin n → R) (z : State R), PostR x z → z.output ≠ none)
    (hpostReal_halted : ∀ (x : Fin n → ℝ) (z : State ℝ), PostReal x z → z.output ≠ none)
    (hpostR_spec : ∀ (x : Fin n → R) (s' : SymState n) (tag : Nat) (st' : State R),
      s'.output = some tag → SymState.Matches x s' st' →
      ((PostSym s' tag).Holds R x ↔ PostR x st'))
    (hpostReal_spec : ∀ (x : Fin n → ℝ) (s' : SymState n) (tag : Nat) (st' : State ℝ),
      s'.output = some tag → SymState.Matches x s' st' →
      ((PostSym s' tag).Holds ℝ x ↔ PostReal x st')) :
    (∀ x : Fin n → R, PreR x →
      ∃ (k : Nat) (tr : Fin (k + 1) → State R),
        Trace p (start dims (List.ofFn x)) k tr ∧ k ≤ B ∧ PostR x (tr (Fin.last k))) ↔
    (∀ x : Fin n → ℝ, PreReal x →
      ∃ (k : Nat) (tr : Fin (k + 1) → State ℝ),
        Trace p (start dims (List.ofFn x)) k tr ∧ k ≤ B ∧ PostReal x (tr (Fin.last k))) := by
  have h1 :
      (∀ x : Fin n → R, PreR x →
        ∃ (k : Nat) (tr : Fin (k + 1) → State R),
          Trace p (start dims (List.ofFn x)) k tr ∧ k ≤ B ∧ PostR x (tr (Fin.last k))) ↔
      (∀ x : Fin n → R,
        Pre.Holds R x →
        (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))).Holds R x) := by
    refine forall_congr' fun x => imp_congr (hpreR x).symm ?_
    exact (treeAccepts_unrollProgram_iff p x PostSym (PostR x) (hpostR_halted x)
      (hpostR_spec x) B (initSymState_matches dims x)).symm
  have h2 :
      (∀ x : Fin n → ℝ, PreReal x →
        ∃ (k : Nat) (tr : Fin (k + 1) → State ℝ),
          Trace p (start dims (List.ofFn x)) k tr ∧ k ≤ B ∧ PostReal x (tr (Fin.last k))) ↔
      (∀ x : Fin n → ℝ,
        Pre.Holds ℝ x →
        (TreeAccepts PostSym (unrollProgram p B (initSymState dims n))).Holds ℝ x) := by
    refine forall_congr' fun x => imp_congr (hpreReal x).symm ?_
    exact (treeAccepts_unrollProgram_iff p x PostSym (PostReal x) (hpostReal_halted x)
      (hpostReal_spec x) B (initSymState_matches dims x)).symm
  rw [h1, h2]
  exact orderedFieldRAM_transfer_real_to_realClosed R p dims n B Pre PostSym

end SymbolicRAM

end TruthMines.Core.Optimization.OrderedFieldRAMTransfer
