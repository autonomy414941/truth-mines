module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Sparse affine forms for exact moment certificates

The constant and finite list of indexed coefficients are retained without
normalizing or combining equal terms. Both the 29-variable and the
63-variable moment-certificate engines apply this same representation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification

/-! ### Sparse affine forms -/

/-- Sparse affine form `const + ∑ (k, c) ∈ terms, c * v_k` over a coefficient type `F`. -/
structure SparseAffineForm (d : Nat) (F : Type) where
  const : F
  terms : List (Fin d × F)
  deriving DecidableEq, Repr

namespace SparseAffineForm

variable {d : Nat}

def zero {F : Type} [Zero F] : SparseAffineForm d F := ⟨0, []⟩

def ofConst {F : Type} (c : F) : SparseAffineForm d F := ⟨c, []⟩

def ofVar {F : Type} [Zero F] [One F] (k : Fin d) : SparseAffineForm d F := ⟨0, [(k, 1)]⟩

def add {F : Type} [Add F] (f g : SparseAffineForm d F) : SparseAffineForm d F :=
  ⟨f.const + g.const, f.terms ++ g.terms⟩

def smul {F : Type} [Mul F] (s : F) (f : SparseAffineForm d F) : SparseAffineForm d F :=
  ⟨s * f.const, f.terms.map (fun p => (p.1, s * p.2))⟩

def sub {F : Type} [Add F] [Neg F] [Mul F] [One F] (f g : SparseAffineForm d F) : SparseAffineForm d F :=
  add f (smul (-1) g)

def map {F G : Type} (φ : F → G) (f : SparseAffineForm d F) : SparseAffineForm d G :=
  ⟨φ f.const, f.terms.map (fun p => (p.1, φ p.2))⟩

/-- Evaluate a sparse affine form on its indexed variables. -/
def eval {F : Type} [Add F] [Mul F] [Zero F] (f : SparseAffineForm d F) (v : Fin d → F) : F :=
  f.const + f.terms.foldr (fun p acc => p.2 * v p.1 + acc) 0

@[simp]
lemma eval_zero {F : Type} [Semiring F] (v : Fin d → F) :
    (zero : SparseAffineForm d F).eval v = 0 := by
  simp [zero, eval]

@[simp]
lemma eval_ofConst {F : Type} [Semiring F] (c : F) (v : Fin d → F) :
    (ofConst c).eval v = c := by
  simp [ofConst, eval]

@[simp]
lemma eval_ofVar {F : Type} [Semiring F] (k : Fin d) (v : Fin d → F) :
    (ofVar k : SparseAffineForm d F).eval v = v k := by
  simp [ofVar, eval]

private lemma foldr_append_terms {F : Type} [CommSemiring F]
    (l1 l2 : List (Fin d × F)) (v : Fin d → F) :
    (l1 ++ l2).foldr (fun p acc => p.2 * v p.1 + acc) 0 =
      l1.foldr (fun p acc => p.2 * v p.1 + acc) 0 +
        l2.foldr (fun p acc => p.2 * v p.1 + acc) 0 := by
  induction l1 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    ring

@[simp]
lemma eval_add {F : Type} [CommSemiring F] (f g : SparseAffineForm d F) (v : Fin d → F) :
    (f.add g).eval v = f.eval v + g.eval v := by
  unfold add eval
  dsimp only
  rw [foldr_append_terms]
  ring

private lemma foldr_map_smul {F : Type} [CommSemiring F]
    (s : F) (l : List (Fin d × F)) (v : Fin d → F) :
    (l.map (fun p => (p.1, s * p.2))).foldr (fun p acc => p.2 * v p.1 + acc) 0 =
      s * l.foldr (fun p acc => p.2 * v p.1 + acc) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    ring

@[simp]
lemma eval_smul {F : Type} [CommSemiring F] (s : F) (f : SparseAffineForm d F) (v : Fin d → F) :
    (f.smul s).eval v = s * f.eval v := by
  unfold smul eval
  dsimp only
  rw [foldr_map_smul]
  ring

@[simp]
lemma eval_sub {F : Type} [CommRing F] (f g : SparseAffineForm d F) (v : Fin d → F) :
    (f.sub g).eval v = f.eval v - g.eval v := by
  unfold sub
  rw [eval_add, eval_smul]
  ring

lemma eval_map_ratCast (f : SparseAffineForm d ℚ) (v : Fin d → ℝ) :
    (f.map (Rat.cast : ℚ → ℝ)).eval v =
      (f.const : ℝ) + f.terms.foldr (fun p acc => (p.2 : ℝ) * v p.1 + acc) 0 := by
  unfold map eval
  dsimp only
  congr 1
  induction f.terms with
  | nil => simp
  | cons hd tl ih => simp [ih]


/-- List-sum form of the same evaluator, convenient for the block-moment certificates. -/
lemma eval_eq_sum {F : Type} [Add F] [Mul F] [Zero F]
    (f : SparseAffineForm d F) (v : Fin d → F) :
    f.eval v = f.const + (f.terms.map (fun p => p.2 * v p.1)).sum := by
  unfold eval
  congr 1
  induction f.terms with
  | nil => rfl
  | cons hd tl ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

lemma eval_map_ratCast_sum (f : SparseAffineForm d ℚ) (v : Fin d → ℝ) :
    (f.map (Rat.cast : ℚ → ℝ)).eval v =
      (f.const : ℝ) + (f.terms.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
  rw [eval_eq_sum]
  simp [map, List.map_map]
  rfl

lemma eval_map_intCast_sum (f : SparseAffineForm d Int) (v : Fin d → ℝ) :
    (f.map (Int.cast : Int → ℝ)).eval v =
      (f.const : ℝ) + (f.terms.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
  rw [eval_eq_sum]
  simp [map, List.map_map]
  rfl

end SparseAffineForm

end TruthMines.Core.Verification
