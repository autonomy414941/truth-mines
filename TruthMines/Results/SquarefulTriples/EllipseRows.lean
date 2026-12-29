module

public import TruthMines.Results.SquarefulTriples.Alternation

/-!
# Each coordinate slice of a quadratic sublevel set is an interval
-/

@[expose] public section

open Finset

namespace SquarefulTriples.Grid

private lemma parabola_end {a b c d : ℝ} (ha : 0 ≤ a) {x y : ℤ}
    (hx : a*x^2+b*x+c ≤ d) (hy : a*y^2+b*y+c ≤ d)
    (he : d < a*((x:ℝ)+1)^2+b*(x+1)+c) : y ≤ x := by
  by_contra! h
  have h₁ : (x:ℝ)+1 ≤ y := by exact_mod_cast h
  have h₂ : 0 < a*(y+(x:ℝ)+1)+b := by
    linarith [mul_nonneg ha (show 0 ≤ (y:ℝ)-x by linarith)]
  linarith [mul_nonneg (sub_nonneg.mpr h₁) h₂.le]

def horiz (w : Dir) : Dir := (w.1+1,w.2)

def vert (w : Dir) : Dir := (w.1,w.2+1)

namespace Quad

variable {q : Quad} {u v : Dir} {t X : ℝ} {r : Finset ℤ}

def window (q : Quad) (u v : Dir) (t X : ℝ) :=
  {w : Dir | t * q.val (mix u v w) ≤ X^2}

def evenFirst (w : Dir) := w.1 % 2 = 0

def evenSecond (w : Dir) := w.2 % 2 = 0

def striped (q : Quad) (u v : Dir) (t X : ℝ) :=
  {w | w ∈ q.window u v t X ∧ evenFirst w}

def checked (q : Quad) (u v : Dir) (t X : ℝ) :=
  {w | w ∈ q.striped u v t X ∧ evenSecond w}

lemma horiz_end (ht : 0 < t) (w z : Dir) (hw : w ∈ q.window u v t X) (hz : z ∈ q.window u v t X)
    (hh : w.2 = z.2) (he : horiz w ∉ q.window u v t X) : z.1 ≤ w.1 := by
  let a := t * q.val u
  let b := t * 2 * q.pair u v * w.2
  let c := t * q.val v * (w.2 : ℝ)^2
  have ha : 0 ≤ a := mul_nonneg ht.le (by exact_mod_cast q.nonneg u)
  have f (p : Dir) (hp : w.2 = p.2) :
      p ∈ q.window u v t X ↔ a*p.1^2+b*p.1+c ≤ X^2 := by
    simp only [window,Set.mem_ofPred,expansion,a,b,c,← hp]
    push_cast
    ring_nf
  rw [f w rfl] at hw
  rw [f z hh] at hz
  rw [f (horiz w) rfl,not_le] at he
  simp only [horiz,Int.cast_add,Int.cast_one] at he
  exact parabola_end ha hw hz he

lemma vert_end (ht : 0 < t) (w z : Dir) (hw : w ∈ q.striped u v t X) (hz : z ∈ q.striped u v t X)
    (hh : w.1 = z.1) (he : vert w ∉ q.striped u v t X) : z.2 ≤ w.2 := by
  let a := t * q.val v
  let b := t * 2 * q.pair u v * w.1
  let c := t * q.val u * (w.1 : ℝ)^2
  have ha : 0 ≤ a := mul_nonneg ht.le (by exact_mod_cast q.nonneg v)
  have f (p : Dir) (hp : w.1 = p.1) :
      p ∈ q.window u v t X ↔ a*p.2^2+b*p.2+c ≤ X^2 := by
    simp only [window,Set.mem_ofPred,expansion,a,b,c,← hp]
    push_cast
    ring_nf
  have he' : vert w ∉ q.window u v t X := fun h => he ⟨h,hw.2⟩
  rw [f (vert w) rfl,not_le] at he'
  simp only [vert,Int.cast_add,Int.cast_one] at he'
  exact parabola_end ha ((f w rfl).mp hw.1) ((f z hh).mp hz.1) he'

lemma rows (ht : 0 < t)
    (hr : ∀ w ∈ q.window u v t X, w.1 ∈ r ∧ w.2 ∈ r) :
    Rows (q.window u v t X) horiz Prod.snd r ∧
    Rows (q.striped u v t X) vert Prod.fst r := by
  have hf : (q.window u v t X).Finite := by
    apply (r.finite_toSet.prod r.finite_toSet).subset
    exact fun w hw => hr w hw
  refine ⟨⟨hf,?_,fun w hw => (hr w hw).2,?_⟩,⟨hf.subset (fun _ hw => hw.1),?_,
    fun w hw => (hr w hw.1).1,?_⟩⟩
  · intro w z he
    simpa [horiz,Prod.ext_iff] using he
  · intro w hw z hz he ha hb
    exact Prod.ext (le_antisymm (horiz_end ht z w hz hw he.symm hb) (horiz_end ht w z hw hz he ha)) he
  · intro w z he
    simpa [vert,Prod.ext_iff] using he
  · intro w hw z hz he ha hb
    exact Prod.ext he (le_antisymm (vert_end ht z w hz hw he.symm hb) (vert_end ht w z hw hz he ha))

end Quad
end SquarefulTriples.Grid
