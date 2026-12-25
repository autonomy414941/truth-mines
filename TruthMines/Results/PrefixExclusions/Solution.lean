module

public import TruthMines.Results.PrefixExclusions.Statement
import TruthMines.Results.PrefixExclusions.Diagonal

/-!
# Proofs for Krajíček's Prefix-Exclusion Question (Problem 2.4)
-/

namespace TruthMines.Results.PrefixExclusions

public theorem negative_answer : Claim.negative_answer :=
  fun T => ⟨diagonal T.enum, diagonal_counterexample T ⟨reader, recognizes_diagonal T.enum⟩⟩

public theorem problem_2_4 : Claim.problem_2_4 := by
  rintro ⟨T, hT⟩
  obtain ⟨L, ⟨R, hr⟩, h1, _, hmiss⟩ := negative_answer T
  have hinf : ∀ n : ℕ, ∃ x : Word, n ≤ x.length ∧ x ∈ L := by
    intro n
    exact ⟨true :: List.replicate n false, by simp, h1 _⟩
  obtain ⟨p, hp, he, k, hk, hc⟩ := hT L ⟨T.enum, R, hr⟩ hinf
  let v := List.replicate (k - (p.length + 1)) false
  have hv : (cone p ++ v).length = k := by
    simp only [cone, v, List.length_append, List.length_cons, List.length_replicate]
    omega
  obtain ⟨hexc, hn⟩ := hmiss p hp (by rw [he]; exact fun _ => Iff.rfl) v
  exact hn (hc _ hv hexc)

end TruthMines.Results.PrefixExclusions
