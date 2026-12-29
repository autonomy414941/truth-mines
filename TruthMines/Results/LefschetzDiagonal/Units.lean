module

public import TruthMines.Results.LefschetzDiagonal.Partial

/-! Decreasing induction on primitive weights to obtain the matrix units. -/

@[expose] public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {G : ℤ → Submodule ℚ V} {L T : Module.End ℚ V} {n : ℕ}

variable {A : Subalgebra ℚ (End ℚ V)} {w : ℕ} {S : End ℚ V}

/-- Matrix units in the indicated endomorphism algebra. -/
def Units (n : ℕ) (G : ℤ → Submodule ℚ V) (L : End ℚ V)
    (A : Subalgebra ℚ (End ℚ V)) : Prop :=
  ∀ w ≤ n, ∀ a ≤ w, ∀ b ≤ w, ∃ R ∈ A, UnitAt n G L w a b R

/-- Project away the strings above weight w. -/
def Selects (n : ℕ) (G : ℤ → Submodule ℚ V)
    (L : End ℚ V) (w : ℕ) (S : End ℚ V) : Prop :=
  ∀ v ≤ n, ∀ i ≤ v, ∀ u, Bottom G L v u →
    S ((L^i) u) = if v ≤ w then (L^i) u else 0

theorem Selects.below (h : Strings n G L) (hs : Selects n G L w S)
    {k : ℤ} (hk : k < -(w : ℤ)) {x : V} (hx : x ∈ G k) : S x = 0 := by
  have he : G k ≤ LinearMap.ker S := by
    apply h.bound
    intro v hv i hi u hu hc
    rw [LinearMap.mem_ker, hs v hv i hi u hu, ite_eq_right (by omega)]
  exact LinearMap.mem_ker.mp (he hx)

theorem Selects.unit (h : Strings n G L) (hL : L ∈ A) (hp : Partial n G L A)
    (hw : w ≤ n) (hS : S ∈ A) (hs : Selects n G L w S) (a b : ℕ) (hb : b ≤ w) :
    ∃ P ∈ A, UnitAt n G L w a b P := by
  obtain ⟨R, hR, hg, hr⟩ := hp w hw
  refine ⟨L^a * (S * (R * (L^(w-b) * S))), A.mul_mem (A.pow_mem hL a)
    (A.mul_mem hS (A.mul_mem hR (A.mul_mem (A.pow_mem hL _) hS))), ?_⟩
  intro v hv i hi u hu
  simp only [End.mul_apply, hs v hv i hi u hu]
  by_cases hvw : v ≤ w
  · rw [ite_eq_left hvw, ← End.mul_apply (L^(w-b)) (L^i), ← pow_add]
    by_cases hit : v = w ∧ i = b
    · rw [ite_eq_left hit]
      obtain ⟨rfl, rfl⟩ := hit
      rw [Nat.sub_add_cancel hb, hr _ hu]
      have hsu := hs v hv 0 (Nat.zero_le _) u hu
      simpa [hvw] using congrArg (L^a) hsu
    · rw [ite_eq_right hit]
      by_cases above : v < w-b+i
      · rw [hu.above above, map_zero, map_zero, map_zero]
      · have low := hg _ _ (hu.degree h (w-b+i))
        rw [hs.below h (by omega) low, map_zero]
  · rw [ite_eq_right hvw, ite_eq_right (by omega : ¬(v = w ∧ i = b))]
    simp

theorem Selects.lower (h : Strings n G L) (hL : L ∈ A) (hp : Partial n G L A)
    (hw : w+1 ≤ n) (hS : S ∈ A) (hs : Selects n G L (w+1) S) :
    ∃ R ∈ A, Selects n G L w R := by
  classical
  have unit (a : ℕ) : ∃ P ∈ A, UnitAt n G L (w+1) a a P := by
    by_cases ha : a ≤ w+1
    · exact hs.unit h hL hp hw hS a a ha
    · refine ⟨0, A.zero_mem, ?_⟩
      intro v _ i hi u _
      rw [ite_eq_right (by omega : ¬(v = w+1 ∧ i = a))]
      rfl
  choose P hP huP using unit
  refine ⟨S - ∑ a ∈ range (w+2), P a, A.sub_mem hS (A.sum_mem fun a _ => hP a), ?_⟩
  intro v hv i hi u hu
  rw [LinearMap.sub_apply, LinearMap.sum_apply, hs v hv i hi u hu]
  by_cases hit : v = w+1
  · subst v
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)), huP i _ hv i hi u hu]
    · simp
    · intro j _ ne
      rw [huP j _ hv i hi u hu, ite_eq_right (by omega)]
  · have hiff : v ≤ w+1 ↔ v ≤ w := by omega
    simp [huP _ v hv i hi u hu, hit, hiff]

theorem Partial.units (h : Strings n G L) (hL : L ∈ A) (hp : Partial n G L A) :
    Units n G L A := by
  intro w hw a _ b hb
  have sel : ∃ S ∈ A, Selects n G L w S := by
    refine Nat.decreasingInduction' (P := fun i => ∃ S ∈ A, Selects n G L i S) ?_ hw ?_
    · rintro i hi _ ⟨S, hS, hs⟩
      exact hs.lower h hL hp hi hS
    · refine ⟨1, A.one_mem, ?_⟩
      intro v hv i _ u _
      rw [End.one_apply, ite_eq_left hv]
  obtain ⟨S, hS, hs⟩ := sel
  exact hs.unit h hL hp hw hS a b hb

end TruthMines.Results.LefschetzDiagonal
