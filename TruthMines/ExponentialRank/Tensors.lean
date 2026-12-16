import TruthMines.ExponentialRank.Cone
import TruthMines.ExponentialRank.Estimate
import TruthMines.ExponentialRank.Probability

/-! A tensor with input spaces indexed by S and output coordinates indexed
by O. The input spaces may have different dimensions. -/

namespace TruthMines.ExponentialRank
open Finset
open scoped Classical
noncomputable section

variable {F K S O : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Fintype S] [DecidableEq S] {I : S → Type} [∀ i, Fintype (I i)]

def slots (j : ∀ i, I i) (i : S) : Σ i, I i := ⟨i, j i⟩

def contract (T : O → (∀ i, I i) → F) (x : ∀ i, I i → F) (o : O) : F :=
  ∑ j : ∀ i, I i, T o j * ∏ i, x i (j i)

/-- The geometric rank is the codimension of the zero locus of the contraction.
Here a point of this locus is represented by its flattened input coordinates. -/
def GeomAtLeast (T : O → (∀ i, I i) → F) (r : ℕ) : Prop := Codim slots T r

/-- Zero probability under independent uniform inputs. Equivalently the
additive-character bias after averaging out the last slot. -/
def bias (T : O → (∀ i, I i) → F) : ℝ :=
  chance (fun x => ∀ o, contract T x o = 0)

def analyticRank (T : O → (∀ i, I i) → F) : ℝ :=
  -Real.log (bias T) / Real.log (Fintype.card F)

variable [Nonempty S]

theorem bias_pos (T : O → (∀ i, I i) → F) : 0 < bias T :=
  chance_pos ⟨0, by simp [contract]⟩

omit [Fintype F] in
theorem bias_extension (K : Type) [Field K] [Fintype K] [Algebra F K] [Fintype O]
    {T : O → (∀ i, I i) → F} {r : ℕ} (h : GeomAtLeast T r)
    (hq : (3 * Fintype.card S)^2 ≤ Fintype.card K) :
    bias (extend K T)^2 * (Fintype.card K : ℝ)^r ≤ 1 := by
  let Ω := {x : ∀ i, I i → K // ∀ o, contract (extend K T) x o = 0}
  let e := Equiv.piCurry (α := S) (β := I) (fun _ _ => K)
  let x := fun w : Ω => e.symm w.val
  have hx : Function.Injective x := e.symm.injective.comp Subtype.val_injective
  have hz : ∀ w o, value slots (extend K T o) (x w) = 0 := fun w o => w.property o
  have hh := cone_bound h x hx hz
  have he : Fintype.card (∀ i, I i → K) = Fintype.card K ^ Fintype.card (Σ i, I i) :=
    (Fintype.card_congr e.symm).trans Fintype.card_fun
  rw [bias, chance_eq, he, Nat.cast_pow]
  convert grid_probability hq Fintype.one_lt_card (Codim.le_card h) hh using 6

end
end TruthMines.ExponentialRank
