module

public import TruthMines.Results.TwoCycleReset.Rotations
public import TruthMines.Core.Automata.Krylov

/-!
# Detecting variation of a weighted count

This is the strictness part of the weighted extension method. The
first n translates of a rational row detect any change that can occur
under words of arbitrary length. A reset makes an intermediate value
impossible.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {X Y F : Finset Q} {N M v : ℕ}

def weight (X Y : Finset Q) (N M : ℕ) (x : Q) : ℚ :=
  (if x ∈ X then (N:ℚ) else 0) + (if x ∈ Y then (M:ℚ) else 0)

omit [Fintype Q] in
lemma weight_sum (X Y F : Finset Q) (N M : ℕ) :
    ∑ x ∈ F, weight X Y N M x = score N M #(X ∩ F) #(Y ∩ F) := by
  simp only [weight,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    nsmul_eq_mul,score,Nat.cast_add,Nat.cast_mul]
  rw [inter_comm F X,inter_comm F Y]
  ring

/-- A rational row cannot give the same intermediate mass on all
short preimages of a test in a synchronizing automaton. -/
lemma weighted_variation (hs : A.IsSynchronizing) (p : Q → ℚ) {v : ℚ}
    (hv : 0 < v) (hv' : v < ∑ x, p x)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q →
      ∑ x ∈ A.preimage F u, p x = v) : False := by
  obtain ⟨w,y,hw⟩ := hs
  have hw' := A.sum_preimage_eq_of_short p F h w
  by_cases hy : y ∈ F
  · have hf : A.preimage F w = univ := by ext; simp [hw,hy]
    rw [hf] at hw'
    exact hv'.ne hw'.symm
  have hf : A.preimage F w = ∅ := by ext; simp [hw,hy]
  rw [hf,sum_empty] at hw'
  exact hv.ne hw'

lemma variation (hs : A.IsSynchronizing)
    (hv : 0 < v) (hv' : v < score N M #X #Y)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q →
      score N M #(X ∩ A.preimage F u) #(Y ∩ A.preimage F u) = v) : False := by
  let p := weight X Y N M
  apply weighted_variation (F := F) hs p (v := v) (by exact_mod_cast hv)
  · rw [show p = weight X Y N M from rfl,weight_sum,inter_univ,inter_univ]
    exact_mod_cast hv'
  intro u hu
  rw [show p = weight X Y N M from rfl,weight_sum,h u hu]

/-- A fixed suffix can be absorbed in the test. -/
lemma variation_suffix (hs : A.IsSynchronizing)
    (hv : 0 < v) (hv' : v < score N M #X #Y) (c : α)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q →
      score N M #(X ∩ A.preimage F (block Q c u (0,0)))
        #(Y ∩ A.preimage F (block Q c u (0,0))) = v) : False := by
  apply variation (F := A.preimage F (List.replicate (Fintype.card Q) c)) hs hv hv'
  intro u hu
  simpa only [block,Nat.zero_add,Nat.add_zero,Automaton.preimage_append] using h u hu

end TruthMines.Results.TwoCycleReset
