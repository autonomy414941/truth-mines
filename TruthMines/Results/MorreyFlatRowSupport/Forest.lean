module

public import TruthMines.Results.MorreyFlatRowSupport.Statement.TaggedTree
public import TruthMines.Results.MorreyFlatRowSupport.CrossingPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! Partial finite trees with bookkeeping for old atoms and new flat leaves. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- A node carries both original mass and correcting mass with proof of the
actual finite tree. Abstracting over a finite family of such nodes permits
two roots to coincide without ever splitting or discarding an original atom. -/
structure ForestNode (P K : Set Row) (p₀ : Row) where
  w : ℝ
  p : Row
  q : Row
  hw : 0 < w
  hp : p ∈ P
  hq : q ∈ K
  μ : AtomicMass
  ν : AtomicMass
  n : ℕ
  k : ℕ
  T : CompletedTree (rowCylinder P K) p₀ w (rows p q) μ ν n k

namespace ForestNode
variable {P K : Set Row} {p₀ : Row}

/-- Signed affine functional represented by a root, relative to the
prescribed correction plane. -/
def value (x : ForestNode P K p₀) (z : Row) : ℝ := lineValue p₀ x.w x.p x.q z

/-- The mass-weighted mean of scalar rows (defined for positive total mass
in actual use). -/
def avg (u v : ℝ) (x y : Row) : Row := (u/(u+v)) • x + (v/(u+v)) • y

theorem avg_mem {U : Set Row} (hU : Convex ℝ U) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) {a b : Row} (ha : a ∈ U) (hb : b ∈ U) :
    avg u v a b ∈ U := by
  have h := add_pos hu hv
  exact hU ha hb (div_nonneg hu.le h.le) (div_nonneg hv.le h.le)
    (by rw [← add_div, div_self (ne_of_gt h)])

theorem rows_avg (u v : ℝ) (h : 0 < u+v) (a b c d : Row) :
    (u+v) • rows (avg u v a c) (avg u v b d) = u • rows a b + v • rows c d := by
  ext i j
  fin_cases i <;> simp [rows,avg,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul] <;> field_simp <;> ring

/-- Merge two roots with singular difference into a single node of an
admissible forest. -/
def merge (hP : Convex ℝ P) (hK : Convex ℝ K) (x y : ForestNode P K p₀)
    (h : (rows x.p x.q - rows y.p y.q).det = 0) : ForestNode P K p₀ where
  w := x.w+y.w
  p := avg x.w y.w x.p y.p
  q := avg x.w y.w x.q y.q
  hw := add_pos x.hw y.hw
  hp := avg_mem hP x.hw y.hw x.hp y.hp
  hq := avg_mem hK x.hw y.hw x.hq y.hq
  μ := x.μ+y.μ
  ν := x.ν+y.ν
  n := x.n+y.n
  k := x.k+y.k
  T := .join x.T y.T h (by exact ⟨avg_mem hP x.hw y.hw x.hp y.hp,
    avg_mem hK x.hw y.hw x.hq y.hq⟩)
    (rows_avg _ _ (add_pos x.hw y.hw) _ _ _ _)

/-- A correcting leaf alone has zero value everywhere. -/
def flat (hp₀ : p₀ ∈ P) (w : ℝ) (hw : 0 < w) (q : Row) (hq : q ∈ K) : ForestNode P K p₀ where
  w := w
  p := p₀
  q := q
  hw := hw
  hp := hp₀
  hq := hq
  μ := 0
  ν := Finsupp.single (rows p₀ q) w
  n := 0
  k := 1
  T := CompletedTree.correcting (S := rowCylinder P K) (p₀ := p₀) (rows p₀ q)
    (by simpa [rowCylinder] using And.intro hp₀ hq) (first_rows p₀ q) w hw

@[simp] theorem value_flat (hp₀ : p₀ ∈ P) (w : ℝ) (hw : 0 < w) (q : Row) (hq : q ∈ K)
    (z : Row) : (flat hp₀ w hw q hq).value z = 0 := by simp [value, flat,lineValue, area]

end ForestNode
end TruthMines.Results.MorreyFlatRowSupport
end
