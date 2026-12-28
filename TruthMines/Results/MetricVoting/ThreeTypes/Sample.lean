module

public import TruthMines.Results.MetricVoting.ThreeTypes.Tests
import TruthMines.Results.MetricVoting.Four.Alternatives
import Mathlib.Tactic.Linarith

/-! # Finite laws from a test inequality for arbitrary nonnegative weights -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

/-- Only the truth values of finitely many events have to be retained. -/
theorem sample {R X : Type} [Fintype R] (event : R → X → Prop) (b : R → ℝ)
    (test : ∀ w : R → ℝ, (∀ i, 0 ≤ w i) → ∀ t : ℝ,
      (∀ x, ∑ i, w i * mark (event i x) ≤ t) → ∑ i, w i * b i ≤ t) :
    ∃ (J : Type) (_ : Fintype J) (p : Lottery J) (x : J → X),
      ∀ i, b i ≤ ∑ j, p.prob j * mark (event i (x j)) := by
  have ne : Nonempty X := by
    by_contra hn
    have := test (fun _ => 0) (fun _ => le_rfl) (-1) (fun x => False.elim (hn ⟨x⟩))
    norm_num at this
  let code (x : X) (i : R) := decide (event i x)
  let J := {s : R → Bool // ∃ x, code x = s}
  let toJ (x : X) : J := ⟨code x,x,rfl⟩
  have : Nonempty J := ⟨toJ (Classical.arbitrary X)⟩
  choose x eq using fun j : J => j.property
  have same (y : X) (i : R) : event i (x (toJ y)) ↔ event i y := by
    have e : code (x (toJ y)) i = code y i := congrFun (eq (toJ y)) i
    simpa [code] using e
  let A (i : R) (j : J) := b i - mark (event i (x j))
  by_cases ok : ∃ p : Lottery J, ∀ i ∈ univ, ∑ j, p.prob j * A i j ≤ 0
  · obtain ⟨p,hp⟩ := ok
    refine ⟨J,inferInstance,p,x,fun i => ?_⟩
    simpa [A,mul_sub,sum_sub_distrib,← sum_mul,p.total,sub_nonpos] using hp i (mem_univ _)
  obtain ⟨s,w,_,_,hw,col⟩ := Four.sparse_alternative A univ ok
  let u (i : R) := if i ∈ s then w i else 0
  have hn (i : R) : 0 ≤ u i := by
    unfold u
    split
    · exact (hw i ‹_›).le
    exact le_rfl
  let F (j : J) := ∑ i, u i * mark (event i (x j))
  obtain ⟨j,_,hj⟩ := univ.exists_max_image F univ_nonempty
  have low : (∑ i, u i * b i) ≤ F j := by
    apply test u hn
    intro y
    simpa [F,same] using hj (toJ y) (mem_univ _)
  have he : 0 < ∑ i, u i * A i j := by simpa [u,ite_mul,← sum_filter] using col j
  simp only [A,mul_sub,sum_sub_distrib,sub_pos] at he
  exact False.elim (he.not_ge low)

end TruthMines.MetricVoting.ThreeTypes
