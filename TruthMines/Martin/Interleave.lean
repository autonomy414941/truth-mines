module

public import TruthMines.Martin.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Bit interleaving as join in the Turing degrees -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def interleave (x y : X) : X :=
  fun i n => if n % 2 = 0 then x i (n/2) else y i (n/2)

theorem measurable_interleave {A : Type} [MeasurableSpace A] {f g : A → X}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => interleave (f a) (g a)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro n
  by_cases hn : n % 2 = 0
  · simp only [interleave,hn,ite_true]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hf)
  · simp only [interleave,hn,ite_false]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hg)

theorem interleave_law :
    MeasurePreserving (fun p : Pair => interleave p.1 p.2) independent fair := by
  let : MeasurableAdd₂ Pair :=
    ⟨((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))⟩
  let : independent.IsAddRightInvariant := prod_invariant fair fair
  apply affine_law (measurable_interleave measurable_fst measurable_snd)
  intro b
  refine ⟨(fun i k => b i (2*k),fun i k => b i (2*k+1)),?_⟩
  intro v
  funext i n
  by_cases h : n % 2 = 0
  · simp [interleave,h,show 2*(n/2) = n by omega]
  · simp [interleave,h,show 2*(n/2)+1 = n by omega]

theorem select_below (x : X) (e : ℕ → ℕ) (he : Primrec e) :
    Below (fun r k => x r (e k)) x := by
  have hp : Primrec₂ (fun (w : Tape) i => w[e i]?) :=
    Primrec.list_getElem?.comp₂ Primrec₂.left (he.comp₂ Primrec₂.right)
  apply below_of_columns hp
  intro i
  constructor
  · intro n
    by_cases hn : e i < n <;> simp [read,hn]; rfl
  · filter_upwards [eventually_gt_atTop (e i)] with n hn
    simp [read,hn]; rfl

theorem below_left (x y : X) : Below x (interleave x y) := by
  have he : (fun r k => interleave x y r (2*k)) = x := by funext i n; simp [interleave]
  have hh := select_below (interleave x y) (fun k => 2*k)
    (Primrec.nat_mul.comp (Primrec.const _) Primrec.id)
  rwa [he] at hh

theorem below_right (x y : X) : Below y (interleave x y) := by
  have he : (fun r k => interleave x y r (2*k+1)) = y := by
    funext i n
    simp [interleave,show (2*n+1)/2 = n by omega]
  have hh := select_below (interleave x y) (fun k => 2*k+1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.id))
  rwa [he] at hh

variable {x y w : X}

theorem Below.join (hx : Below x w) (hy : Below y w) : Below (interleave x y) w := by
  obtain ⟨p,hp,ha⟩ := hx.columns
  obtain ⟨q,hq,hb⟩ := hy.columns
  let f (z : Tape) (i : ℕ) := if i % 2 = 0 then p z (i/2) else q z (i/2)
  have hf : Primrec₂ f :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)) (hp.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (hq.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))).to₂
  apply below_of_columns hf
  intro i
  by_cases hi : i % 2 = 0
  · have he : col (interleave x y) i = col x (i/2) := by funext j; simp [col,interleave,hi]
    simpa only [f,hi,ite_true,he] using ha (i/2)
  · have he : col (interleave x y) i = col y (i/2) := by funext j; simp [col,interleave,hi]
    simpa only [f,hi,ite_false,he] using hb (i/2)

theorem join_below : Below (interleave x y) w ↔ Below x w ∧ Below y w :=
  ⟨fun h => ⟨(below_left _ _).trans h,(below_right _ _).trans h⟩,fun h => h.1.join h.2⟩

theorem join_degree {a b : X} (hx : SameDegree a x) (hy : SameDegree b y) :
    SameDegree (interleave a b) (interleave x y) :=
  ⟨(hx.1.trans (below_left _ _)).join (hy.1.trans (below_right _ _)),
   (hx.2.trans (below_left _ _)).join (hy.2.trans (below_right _ _))⟩

end TruthMines.Martin
