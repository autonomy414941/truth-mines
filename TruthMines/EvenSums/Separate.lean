module

public import TruthMines.EvenSums.Model

/-!
# Decoding signed differences using a coloring of the messages
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} {a b s : ℕ}

def total (f : A → Word a) (u : Tuple s A) (i : Fin a) :=
  ∑ j, (f (u j) i).toNat

/-- The subset-sum condition with coordinates split into two blocks. -/
def Blocks (s : ℕ) (f : A → Word a) (g : A → Word b) : Prop :=
  ∀ u v : Tuple s A, Injective u → Injective v →
    total f u = total f v → total g u = total g v → Set.range u = Set.range v

theorem Design.blocks {h : A → Word (a+b)} (hc : Design s h) :
    Blocks s (fun x i ↦ h x (Fin.castAdd b i)) (fun x i ↦ h x (Fin.natAdd a i)) := by
  intro u v hu hv h1 h2
  apply hc u v hu hv
  intro i
  cases i using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

def cross (u v : Tuple s A) : Tuple s A := fun i ↦ if i.1 then u i else v i

theorem cross_total (f : A → Word a) (u v : Tuple s A) (i : Fin a) :
    total f (cross u v) i = row f u true i + row f v false i := by
  simp [total, cross, Fintype.sum_prod_type, row]

theorem cross_color {u v : Tuple s A} {c : A → Slots s}
    (hu : LeftInverse c u) (hv : LeftInverse c v) : LeftInverse c (cross u v) := by
  intro i
  unfold cross
  split
  · exact hu i
  · exact hv i

theorem Blocks.separate {f : A → Word a} {g : A → Word b}
    (hc : Blocks s f g) {u v : Tuple s A} {c : A → Slots s}
    (hu : LeftInverse c u) (hv : LeftInverse c v)
    (hu' : Match f u) (hv' : Match f v) (hd : delta g u = delta g v) : u = v := by
  have h1 := cross_color hu hv
  have h2 := cross_color hv hu
  have he : Set.range (cross u v) = Set.range (cross v u) := by
    refine hc _ _ h1.injective h2.injective ?_ ?_ <;> funext i <;> rw [cross_total, cross_total]
    · rw [hu' i, hv' i, add_comm]
    · exact delta_eq g hd i
  funext i
  have hx : cross u v i ∈ Set.range (cross v u) := by rw [← he]; exact ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hx
  have hij := congrArg c hj
  rw [h1 i, h2 j] at hij
  subst j
  unfold cross at hj
  split at hj
  · exact hj.symm
  · exact hj

end TruthMines.EvenSums
