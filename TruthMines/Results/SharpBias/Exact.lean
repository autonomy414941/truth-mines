module

public import TruthMines.Results.SharpBias.Descent

/-! Effective bilinear elimination. We do not use any resolution theorems.
First descend in the second variables up to a power of one first variable.
Then strip off that power by descending in the first variables. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open MvPolynomial Finset Matrix
noncomputable section

variable {K σ : Type*} [Field K] [DecidableEq σ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Finset σ} {D : Matrix ι ι (Poly σ K)} {v : ι → Poly σ K}

private theorem torsion (hd : ComplexOn s t D) {i : σ} (hi : i ∈ s)
    (hst : Disjoint s t) {a b : ℕ} (hb : 0 < b) (hv : Pure (wt s t) (a,b) v)
    (hz : D *ᵥ v = 0) : ∃ n : ℕ, Boundary D ((X i : Poly σ K) ^ n • v) := by
  induction t using Finset.induction_on generalizing D v a b with
  | empty =>
    have h := hv.zero_of_unused (AddMonoidHom.snd ℕ ℕ) (by simp [wt]) hb.ne'
    exact ⟨0, 0, by simp [h]⟩
  | @insert j t hj ih =>
    have hjs : j ∉ s := fun h => disjoint_left.mp hst h (mem_insert_self ..)
    have hij : i ≠ j := by rintro rfl; contradiction
    have hi' : i ∉ insert j t := disjoint_left.mp hst hi
    have hw : ∀ l, l ≠ j → wt s t l = wt s (insert j t) l := by
      intro l hl
      simp [wt, hl]
    have hd' := hd.restrict (Subset.refl _) (subset_insert j t) hjs hj hw
    have hst' : Disjoint s t := hst.mono_right (subset_insert j t)
    have step : ∀ n m : ℕ,
        Boundary D ((X j : Poly σ K) ^ n • ((X i : Poly σ K) ^ m • v)) →
        ∃ r : ℕ, Boundary D ((X i : Poly σ K) ^ r • v) := by
      intro n
      induction n with
      | zero => intro m h; exact ⟨m, by simpa using h⟩
      | succ n rec =>
        intro m h
        rw [pow_succ', mul_smul] at h
        have hwt := (hv.coord i m).coord j n
        have he : wt s (insert j t) j +
            (wt s (insert j t) i + (n • wt s (insert j t) j +
              (m • wt s (insert j t) i + (a,b)))) =
            xy + (m + a,n + b) := by
          ext <;> simp [wt, xy, hjs, hi, hi']
        obtain ⟨u, hu⟩ := h
        obtain ⟨z, hp, hz', hback⟩ := descend hd hw he
          (hwt.times (isWeightedHomogeneous_X K _ i))
          ⟨(X i : Poly σ K) • u, by rw [mulVec_smul, hu, smul_comm]⟩
        obtain ⟨p, hp'⟩ := ih hd' hst' (by omega) hp hz'
        have hp := hback ((X i : Poly σ K)^p) (by simpa [hij] using hp')
        rw [← mul_smul, ← pow_succ] at hp
        rw [smul_comm ((X i : Poly σ K)^(p+1)) ((X j : Poly σ K)^n), ← mul_smul ((X i : Poly σ K) ^ (p+1)), ← pow_add] at hp
        exact rec _ hp
    obtain ⟨n, hn⟩ := hd.null i hi j (mem_insert_self ..)
    apply step n n
    rw [← mul_smul, ← mul_pow, mul_comm (X j)]
    exact hn.solve hz

theorem ComplexOn.exact (hd : ComplexOn s t D) (hst : Disjoint s t)
    {a b : ℕ} (ha : 0 < a) (hb : #s ≤ b) (hv : Pure (wt s t) (a,b) v)
    (hz : D *ᵥ v = 0) : Boundary D v := by
  induction s using Finset.induction_on generalizing D v a b with
  | empty =>
    have h := hv.zero_of_unused (AddMonoidHom.fst ℕ ℕ) (by simp [wt]) ha.ne'
    exact ⟨0, by simp [h]⟩
  | @insert i s hi ih =>
    have hit : i ∉ t := disjoint_left.mp hst (mem_insert_self ..)
    have hw : ∀ l, l ≠ i → wt s t l = wt (insert i s) t l := by
      intro l hl
      simp [wt, hl]
    have hd' := hd.restrict (subset_insert i s) (Subset.refl _) hi hit hw
    have hst' : Disjoint s t := hst.mono_left (subset_insert i s)
    rw [card_insert_of_notMem hi] at hb
    obtain ⟨n, hn⟩ := torsion hd (mem_insert_self ..) hst (by omega) hv hz
    induction n with
    | zero => simpa using hn
    | succ n rec =>
      rw [pow_succ', mul_smul] at hn
      have he : wt (insert i s) t i + (n • wt (insert i s) t i + (a,b)) =
          xy + (n + a,b - 1) := by
        ext <;> simp [wt, xy, hit]; omega
      obtain ⟨z, hp, hz', hback⟩ := descend hd hw he (hv.coord i n) hn
      have hh := ih hd' hst' (by omega) (by omega) hp hz'
      apply rec
      simpa using hback 1 (by simpa using hh)

end
end TruthMines.Results.SharpBias
