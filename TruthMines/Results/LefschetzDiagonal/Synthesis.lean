module

public import TruthMines.Results.LefschetzDiagonal.Units

/-! Finite synthesis of the weighted solution and of all inverse powers. -/

public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {G : ℤ → Submodule ℚ V} {L T : Module.End ℚ V} {n : ℕ}

variable {A : Subalgebra ℚ (End ℚ V)}

/-- Out-of-range indices just give the zero operator. -/
theorem Units.padded (p : Units n G L A) (w a b : ℕ) :
    ∃ R ∈ A, UnitAt n G L w a b R := by
  by_cases valid : w ≤ n ∧ a ≤ w ∧ b ≤ w
  · exact p w valid.1 a valid.2.1 b valid.2.2
  · refine ⟨0, A.zero_mem, ?_⟩
    intro v hv i hi u hu
    split
    · rename_i he
      exact (hu.above (show v < a by omega)).symm
    · rfl

/-- Assemble an operator that sends each string position to the requested
multiple of another position on the same string. -/
theorem Units.synthesize (p : Units n G L A) (a : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℚ) :
    ∃ R ∈ A, ∀ w ≤ n, ∀ i ≤ w, ∀ u, Bottom G L w u →
      R ((L^i) u) = c w i • (L^(a w i)) u := by
  classical
  choose P hP huP using fun w i => p.padded w (a w i) i
  let F (w i : ℕ) := c w i • P w i
  refine ⟨∑ w ∈ range (n+1), ∑ i ∈ range (n+1), F w i,
    A.sum_mem fun w _ => A.sum_mem fun i _ => A.smul_mem (hP w i) _, ?_⟩
  intro w hw i hi u hu
  rw [LinearMap.sum_apply, sum_eq_single_of_mem w (mem_range.mpr (by omega))]
  · rw [LinearMap.sum_apply, sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · simp [F, huP w i _ hw i hi u hu]
    · intro j _ hj
      simp [F, huP w j _ hw i hi u hu, Ne.symm hj]
  · intro v _ hv
    rw [LinearMap.sum_apply]
    exact sum_eq_zero fun j _ => by simp [F, huP v j _ hw i hi u hu, Ne.symm hv]

theorem Units.diagonal (h : Strings n G L) (p : Units n G L A) : Diagonal G L A := by
  obtain ⟨T, ht, he⟩ := p.synthesize (fun _ i => i-1) weight
  exact ⟨T, ht, equation_of_action h he⟩

theorem Units.inverses (h : Strings n G L) (p : Units n G L A) : Inverses n G L A := by
  intro s _
  obtain ⟨R, hR, hr⟩ := p.synthesize (fun _ i => i-s)
    (fun w i => if 2*i = w+s then 1 else 0)
  have act (w : ℕ) (hw : w ≤ n) (i : ℕ) (hi : i ≤ w) (u : V) (hu : Bottom G L w u)
      (he : 2*i = w+s) : R ((L^i) u) = (L^(i-s)) u := by
    rw [hr w hw i hi u hu, ite_eq_left he, one_smul]
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · apply h.shift
    intro w hw i hi u hu
    by_cases he : 2*i = w+s
    · rw [act w hw i hi u hu he,
        show 2*(i : ℤ)-w+(-2*(s : ℤ)) = 2*((i-s : ℕ) : ℤ)-w by omega]
      exact hu.degree h (i-s)
    · rw [hr w hw i hi u hu, ite_eq_right he, zero_smul]
      exact (G _).zero_mem
  · have he : G (-(s:ℤ)) ≤ LinearMap.eqLocus (R * L^s) 1 := by
      apply h.bound
      intro w hw i hi u hu hk
      rw [LinearMap.mem_eqLocus, End.mul_apply, End.one_apply, ← End.mul_apply (L^s) (L^i), ← pow_add,
        act w hw (s+i) (by omega) u hu (by omega), Nat.add_sub_cancel_left]
    exact fun _ hx => LinearMap.mem_eqLocus.mp (he hx)
  · have he : G (s:ℤ) ≤ LinearMap.eqLocus (L^s * R) 1 := by
      apply h.bound
      intro w hw i hi u hu hk
      rw [LinearMap.mem_eqLocus, End.mul_apply, End.one_apply, act w hw i hi u hu (by omega),
        ← End.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega : s ≤ i)]
    exact fun _ hx => LinearMap.mem_eqLocus.mp (he hx)

end TruthMines.Results.LefschetzDiagonal
