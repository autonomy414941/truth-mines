module

public import TruthMines.Results.FractionalSpectrum.Statement
import TruthMines.Results.FractionalSpectrum.Barrier
import TruthMines.Core.Combinatorics.GraphSpectrum.Catalyst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs for fractionally equivalent graphs with different spectral values

A negative answer to Fritz's Problem 6.8 (arXiv:1901.01090).
The two-fold clique blow-ups admit maps both ways, yet a finite
graph spectral point strictly separates the original graphs.
-/

noncomputable section

open scoped Classical Matrix
open Finset Matrix

open TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.FractionalSpectrum

open TruthMines.Core.Combinatorics.GraphSpectrum
open TruthMines.Core.Combinatorics.GraphSpectrum.FiniteGraphs

private theorem reverse_map (d : ℕ) : (target d).Maps (source d) := by
  let e : Fin d × Fin 2 ≃ Token d := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let p (i : Fin d) : Pair d := ⟨(e (i,0),e (i,1)),fun he =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (e.injective he))⟩
  have inv (i : Fin d) (t : Token d) (h : Has (p i) t) : (e.symm t).1 = i := by
    rcases h with rfl|rfl <;> simp [p]
  refine ⟨fun x => (x.1,p x.2), ?_⟩
  rintro x y (h|⟨he,h⟩)
  · exact .inl h
  · refine .inr ⟨he,?_⟩
    rintro ⟨t,hx,hy⟩
    exact h ((inv _ t hx).symm.trans (inv _ t hy))

private theorem reverse_double (d : ℕ) :
    (lex (target d) (.clique 2)).Maps (lex (source d) (.clique 2)) := by
  obtain ⟨f,hf⟩ := reverse_map d
  refine ⟨fun x => (f x.1,x.2), ?_⟩
  rintro x y (h|⟨he,h⟩)
  · exact .inl (hf h)
  · exact .inr ⟨congrArg f he,h⟩

/-- The spectral point may depend on the alphabet size. -/
private theorem strict {d q : ℕ} (hd : Large d q) :
    ∃ f : Graph → ℝ, Spectral Graph.Small f ∧ f (target d) < f (source d) := by
  obtain ⟨c,hc,h⟩ := barrier hd
  have g := small_source d
  have k := small_target d
  have above : (Graph.clique 1).Maps (target d) :=
    ⟨fun _ => ((0 : Site),(⟨0,hd.pos⟩ : Fin d)), fun a b ha =>
      (ha.ne (Subsingleton.elim (α := Fin 1) a b)).elim⟩
  obtain ⟨f, hf, le⟩ := witness_scaled g k above c (c+1) c (by omega) h
  rw [Nat.cast_add, Nat.cast_one] at le
  have hp := hf.mono (Graph.small_clique 1) k above
  rw [hf.norm,Nat.cast_one] at hp
  refine ⟨f,hf,?_⟩
  exact (mul_lt_mul_iff_right₀ (by exact_mod_cast hc : (0 : ℝ) < c)).mp (by linarith)

/-- A two-fold fractional homomorphism in the sense of Fritz need
not be monotone for every semiring-homomorphic graph invariant. -/
public theorem fritz : Claim.fritz := by
  obtain ⟨d,q,hd⟩ := exists_large
  obtain ⟨f,hf,h⟩ := strict hd
  exact ⟨source d,target d,f,small_source d,small_target d,hf,fractional d,reverse_double d,h⟩

end TruthMines.Results.FractionalSpectrum
