module

public import TruthMines.Results.GaussianPeriods.Independence
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# All harmonic polylogarithms at i

Interleave the powers of π with the terminal-Y words. On a bounded
weight interval the resulting independent family spans a space of
dimension at least the number of binary words. The shuffle identities
put that space inside the span of the path coefficients.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves MixedTate.Hoffman
open TruthMines.Results.DeligneEulerSums

def withTail (p : ℕ × Sequence) := pathWord p.2 ++ List.replicate p.1 false

theorem withTail_surjective : Function.Surjective withTail := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact ⟨(0,⟨[], by simp [Positive]⟩),rfl⟩
  | append_singleton w b ih =>
    obtain ⟨⟨a,⟨s,hs⟩⟩,rfl⟩ := ih
    cases b with
    | false =>
      refine ⟨(a+1,⟨s,hs⟩), ?_⟩
      simp only [withTail, List.append_assoc, List.replicate_succ']
    | true =>
      have hp : Positive (s ++ [a+1]) := by
        intro k hk
        rcases List.mem_append.mp hk with h | h
        · exact hs k h
        · rw [List.mem_singleton.mp h]
          omega
      refine ⟨(0,⟨_,hp⟩),?_⟩
      simp [withTail, pathWord, word_append, word_cons]

theorem shuffle_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) (f : List Bool → M) (u v : List Bool)
    (h : ∀ w : List Bool, w.length = u.length + v.length → f w ∈ S) :
    shuffleSum f u v ∈ S := by
  have g : ∀ w ∈ shuffles u v, f w ∈ S := fun w hw => h w (length_of_mem_shuffles hw)
  unfold shuffleSum
  revert g
  induction shuffles u v with
  | nil => exact fun _ => S.zero_mem
  | cons w l ih =>
    intro g
    rw [List.map_cons, List.sum_cons]
    exact S.add_mem (g w (by simp)) (ih fun b hb => g b (List.mem_cons_of_mem _ hb))

theorem tate_product_mem (S : Submodule qbar ℂ) (p : ℕ × Sequence)
    (h : ∀ w : List Bool, w.length = (withTail p).length → atI w ∈ S) :
    (Real.pi:ℂ)^p.1 * atI (pathWord p.2) ∈ S := by
  have he : (Real.pi:ℂ) = (-2 * iota.val) * atI [false] := by
    rw [atI_X]
    change _ = (-2 * Complex.I) * (2 * Real.pi * Complex.I / 4)
    linear_combination (Real.pi:ℂ) * Complex.I_sq
  have m := shuffle_mem S atI (List.replicate p.1 false) (pathWord p.2)
    (fun w hw => h w (by rw [hw, withTail, List.length_append, Nat.add_comm]))
  rw [shuffle.shuffle] at m
  have e := S.smul_mem ((-2 * iota)^p.1 * (p.1.factorial:qbar)) m
  rw [he, mul_pow, ← shuffle.factorial_mul_replicate]
  change ((((-2 * iota)^p.1 * (p.1.factorial:qbar)):qbar):ℂ) * _ ∈ S at e
  have two : ((2 : qbar) : ℂ) = 2 := by
    rw [show (2:qbar) = (2:ℕ) by norm_num]
    norm_cast
  simpa [mul_assoc, two] using e

theorem bounded (n : ℕ) :
    LinearIndependent qbar fun w : {w : List Bool // w.length ≤ n} => atI w.val := by
  let W := {w : List Bool // w.length ≤ n}
  let : Fintype W := (List.finite_length_le Bool n).fintype
  let f : W → ℂ := fun w => atI w.val
  choose p hp using fun w : W => withTail_surjective w.val
  have inj : Function.Injective p := fun u v h =>
    Subtype.ext ((hp u).symm.trans ((congrArg withTail h).trans (hp v)))
  have hi := (times_pi linear (free.transcendental none)).comp p inj
  have := Module.Finite.span_of_finite qbar (Set.finite_range f)
  change LinearIndependent qbar f
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [← finrank_span_eq_card hi]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  apply tate_product_mem
  intro v hv
  rw [hp] at hv
  exact Submodule.subset_span (Set.mem_range_self (f := f) (⟨v,hv.le.trans w.property⟩ : W))

/-- Linear independence across *all* weights for the full alphabet
of iterated integrals, including arbitrary terminal strings of X. -/
theorem linearIndependent_path_proof : LinearIndependent qbar fun w : List Bool => atI w := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let f : ↥s → {w : List Bool // w.length ≤ s.sup List.length} :=
    fun w => ⟨w.val, Finset.le_sup (f := List.length) w.property⟩
  have hf : Function.Injective f := by
    intro u v h
    have e := congrArg Subtype.val h
    exact Subtype.ext e
  exact (bounded (s.sup List.length)).comp f hf

/-- The full length-n space has the maximal possible dimension. -/
theorem finrank_weight_proof (n : ℕ) :
    Module.finrank qbar (Submodule.span qbar
      (Set.range fun w : List.Vector Bool n => atI w.val)) = 2^n := by
  have h := linearIndependent_path_proof.comp (fun w : List.Vector Bool n => w.val)
    Subtype.val_injective
  exact (finrank_span_eq_card h).trans (by rw [card_vector, Fintype.card_bool])

end TruthMines.Results.GaussianPeriods
