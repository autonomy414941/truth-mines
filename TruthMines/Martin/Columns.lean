module

public import TruthMines.Martin.Collect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Turing operations on rows and columns -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


variable {x y z w : X}

theorem Below.columns (h : Below x w) :
    ∃ f : Tape → ℕ → Option Letter, Primrec₂ f ∧
      ∀ i, Produces (fun n => f (read w n) i) (col x i) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨fun z i => (p.val z)[i]?,Primrec.list_getElem?.comp₂
    (p.property.comp₂ Primrec₂.left) Primrec₂.right,?_⟩
  intro i
  constructor
  · intro n
    dsimp only
    rw [hp.sound n]
    by_cases hn : i < (p.val (read w n)).length
    · exact Or.inr ((List.getElem?_eq_getElem (by simpa)).trans (congrArg some (read_get _ _)))
    · exact Or.inl (List.getElem?_eq_none (by simpa using not_lt.mp hn))
  · filter_upwards [hp.grows.eventually (eventually_gt_atTop i)] with n hn
    rw [hp.sound n]
    exact (List.getElem?_eq_getElem (by simpa)).trans (congrArg some (read_get _ _))

theorem Below.combine (hx : Below x w) (hy : Below y w) (g : Letter → Letter → Letter)
    (hg : ∀ i, g (col x i) (col y i) = col z i) : Below z w := by
  obtain ⟨p,hp,ha⟩ := hx.columns
  obtain ⟨q,hq,hb⟩ := hy.columns
  let op (v : Option Letter × Option Letter) : Option Letter :=
    v.1.bind fun a => v.2.map (g a)
  let f (z : Tape) (i : ℕ) := op (p z i,q z i)
  have hf : Primrec₂ f := ((finite_pr op).comp
    ((hp.comp Primrec.fst Primrec.snd).pair (hq.comp Primrec.fst Primrec.snd))).to₂
  apply below_of_columns hf
  intro i
  constructor
  · intro n
    rcases (ha i).1 n with h|h <;> rcases (hb i).1 n with h'|h' <;>
      simp [f,op,h,h',hg]
  · filter_upwards [(ha i).2,(hb i).2] with n hn hn'
    simp [f,op,hn,hn',hg]

theorem column_below (g : Letter → Letter) (hg : ∀ i, g (col x i) = col z i) : Below z x :=
  (Below.refl x).combine (Below.refl x) (fun a _ => g a) hg

def reorder (r : Row) (x : X) (j : Row) := x (Equiv.swap port r j)

theorem reorder_below (r : Row) (x : X) : Below (reorder r x) x :=
  column_below (fun a j => a (Equiv.swap port r j)) (fun _ => rfl)

theorem reorder_degree (r : Row) (x : X) : SameDegree (reorder r x) x := by
  refine ⟨reorder_below r x,?_⟩
  have he : reorder r (reorder r x) = x := by funext j; simp [reorder]
  have hh := reorder_below r (reorder r x)
  rwa [he] at hh

theorem reorder_law (r : Row) : MeasurePreserving (reorder r) fair fair := by
  apply affine_law (Measurable.of_eval fun j => measurable_pi_apply _)
  intro b
  refine ⟨reorder r b,?_⟩
  intro x
  funext j
  change x (Equiv.swap port r j) + b (Equiv.swap port r (Equiv.swap port r j)) =
    x (Equiv.swap port r j) + b j
  rw [Equiv.swap_apply_self]

end TruthMines.Martin
