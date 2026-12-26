module

public import TruthMines.Results.Cobham.Exponential

/-!
# One scale for all substitutions

Stop at the first iterate with at least n letters. All reachable
letter images there have length O(n), including in the erasing case.
-/

public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Filter Finset

variable {A : Type} [Fintype A] {σ : A → List A} {a : A}

theorem Exponential.unbounded (h : Exponential σ a) (n : ℕ) :
    ∃ k, n ≤ len σ a k := by
  obtain ⟨k,hk⟩ := h.amplify n
  exact ⟨k,by simpa using hk 0⟩

theorem Exponential.first (h : Exponential σ a) (n : ℕ) :
    ∃ k, n ≤ len σ a k ∧ len σ a k ≤ (n+1)*bound σ := by
  refine ⟨Nat.find (h.unbounded n),Nat.find_spec (h.unbounded n),?_⟩
  generalize he : Nat.find (h.unbounded n) = k
  cases k with
  | zero =>
    rw [len_zero]
    exact Nat.mul_pos (Nat.succ_pos _) (one_le_bound σ)
  | succ k =>
    have hu := Nat.find_min (h.unbounded n) (show k < _ by rw [he]; omega)
    exact (len_step ..).trans (Nat.mul_le_mul_right _ (by omega))

theorem Exponential.scales (h : Exponential σ a) :
    ∃ (k : ℕ → ℕ) (M : ℕ), (∀ n, n ≤ len σ a (k n)) ∧
      ∀ b, Reach σ a b → ∀ n, len σ b (k n) ≤ M*(n+1) := by
  choose k h₁ h₂ using h.first
  obtain ⟨D,hD⟩ := comparable σ a
  refine ⟨k,bound σ * D,h₁,fun b hb n => ?_⟩
  calc
    _ ≤ ∑ c ∈ descendants σ a, len σ c (k n) :=
      single_le_sum (f := fun c => len σ c (k n)) (fun _ _ => Nat.zero_le _)
        ((mem_descendants ..).mpr hb)
    _ ≤ (n+1)*bound σ*D := (hD _).trans (Nat.mul_le_mul_right _ (h₂ n))
    _ = _ := by ring

/-- Prolongability and growth already produce an infinite coding. -/
theorem Exponential.generates {B : Type} (h : Exponential σ a) (ha : [a] <+: σ a)
    (code : A → B) : ∃ d : ℕ → B, Generates σ a code d := by
  have hp (n : ℕ) : word σ n a <+: word σ (n+1) a := by
    induction n with
    | zero => simpa [word] using ha
    | succ n ih => exact ih.flatMap σ
  have hq (n m : ℕ) (hle : n ≤ m) : word σ n a <+: word σ m a := by
    induction m, hle using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m _ ih => exact ih.trans (hp m)
  have hc (i : ℕ) : ∃ k, i < (word σ k a).length := h.unbounded (i+1)
  choose k hk using hc
  refine ⟨fun i => code ((word σ (k i) a).get ⟨i,hk i⟩),fun n i hi => ?_⟩
  apply congrArg code
  rcases le_total n (k i) with h|h
  · exact (hq _ _ h).getElem hi
  · exact ((hq _ _ h).getElem (hk i)).symm

end TruthMines.Cobham.Morphism
