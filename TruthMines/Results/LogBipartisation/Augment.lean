module

public import TruthMines.Results.LogBipartisation.Arcs

/-!
# Augmenting along tight paths
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*} {A B : Arcs V} {S T : Set V} {x y : V}
    {p : V → ℕ} {n L r : ℕ}

private lemma push (hc : Compatible B A p) (e : Residual B A p x y) :
    ∃ C, Compatible B C p ∧ (∀ U, net C U = net A U + side U x - side U y) ∧
      ∀ a : V × V, ¬(a = (x,y) ∨ a = (y,x)) → (a ∈ C ↔ a ∈ A) := by
  rcases e with ⟨hb, ha, hp⟩ | ⟨ha, hp⟩
  · refine ⟨insert (x,y) A, hc.insert hb (by omega), fun U => ?_, ?_⟩
    · unfold net
      rw [sum_insert ha]
      change side U x - side U y + _ = _
      omega
    · intro a h
      rw [mem_insert]
      exact or_iff_right (fun he => h (Or.inl he))
  · refine ⟨A.erase (y,x), hc.erase hp, fun U => ?_, ?_⟩
    · have h := add_sum_erase A (flux U) ha
      change side U y - side U x + net (A.erase (y,x)) U = net A U at h
      omega
    · intro a h
      rw [mem_erase]
      exact and_iff_right (fun he => h (Or.inr he))

private lemma along (hc : Compatible B A p)
    (h : Near (Residual B A p) (· ∈ S) n y) :
    ∃ C, Compatible B C p ∧
      (∀ U : Set V, S ⊆ U → net C U = net A U + 1 - side U y) ∧
      ∀ a : V × V, (¬ Near (Residual B A p) (· ∈ S) n a.1 ∨
        ¬ Near (Residual B A p) (· ∈ S) n a.2) → (a ∈ C ↔ a ∈ A) := by
  induction n generalizing y with
  | zero =>
    refine ⟨A, hc, fun U hu => ?_, fun _ _ => Iff.rfl⟩
    simp [side, show y ∈ U from hu h]
  | succ n ih =>
    by_cases h' : Near (Residual B A p) (· ∈ S) n y
    · obtain ⟨C, hC, f, agree⟩ := ih h'
      refine ⟨C, hC, f, fun a ha => agree a ?_⟩
      exact ha.imp (fun g hg => g (hg.mono (by omega))) (fun g hg => g (hg.mono (by omega)))
    obtain ⟨x, hx, e⟩ := Or.resolve_left h h'
    obtain ⟨C, hC, f, agree⟩ := ih hx
    have e' : Residual B C p x y := by
      unfold Residual
      rw [agree (x,y) (Or.inr h'), agree (y,x) (Or.inl h')]
      exact e
    obtain ⟨D, hD, g, stable⟩ := push hC e'
    refine ⟨D, hD, fun U hu => ?_, fun a ha => ?_⟩
    · rw [g, f U hu]
      omega
    · have hfar : ¬ Near (Residual B A p) (· ∈ S) n a.1 ∨
          ¬ Near (Residual B A p) (· ∈ S) n a.2 :=
        ha.imp (fun b hb => b (hb.mono (by omega))) (fun b hb => b (hb.mono (by omega)))
      have eq := agree a hfar
      by_cases hxy : a = (x,y) ∨ a = (y,x)
      · rcases hxy with rfl | rfl
        · exact (ha.elim (fun f => f (hx.mono (by omega))) (fun f => f h)).elim
        · exact (ha.elim (fun f => f h) (fun f => f (hx.mono (by omega)))).elim
      · exact (stable a hxy).trans eq

lemma augment_path (hc : Compatible B A p) (hb : Balanced A S T r)
    (h : Near (Residual B A p) (· ∈ S) n y) (hy : y ∈ T) :
    ∃ C, Compatible B C p ∧ Balanced C S T (r+1) := by
  obtain ⟨C, hC, g, _⟩ := along hc h
  refine ⟨C, hC, fun U hu => ?_⟩
  rw [g U hu.1, hb U hu]
  simp [side, hu.2 y hy]

end TruthMines.Results.LogBipartisation
