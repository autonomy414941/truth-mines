module

public import TruthMines.Results.Martin.Collect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Turing operations on rows and columns -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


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


end TruthMines.Results.Martin
