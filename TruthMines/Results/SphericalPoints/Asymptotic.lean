module

public import TruthMines.Results.SphericalPoints.Classification
public import TruthMines.Results.SphericalPoints.Total

/-!
# A power-saving asymptotic for every spherical Campana signature

Count positive primitive solutions x+y=z ≤ B with the three integers
respectively p-full, q-full and r-full. The exponents need have no
particular order. The leading constant is strictly positive.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace SphericalPoints

variable {p q r : ℕ}

lemma exponent_eq (s : Signature) :
    exponent (s.p .a) (s.p .b) (s.p .c) = 2/(s.m : ℝ) := by
  have hm := s.mpos
  have e (i) : 1/(s.p i : ℝ) = (s.n i : ℝ)/s.m := by
    have := s.ppos i
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,s.prod_cast]
  rw [exponent,e,e,e,← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,s.sum,
    Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

/-- All ordered spherical signatures, with no solubility hypothesis. -/
theorem power_saving (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (he : 0 < exponent p q r) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples p q r B) : ℝ) - C * B^(exponent p q r)| ≤ K * B^(exponent p q r - δ) := by
  obtain ⟨⟨s,rfl,rfl,rfl⟩,⟨t,ht⟩,_⟩ := classify hp hq hr he
  have hn : (s.points (t.2.2 : ℝ)).Nonempty := ⟨t,mem_triples.mpr ⟨ht,le_rfl⟩⟩
  rw [exponent_eq]
  exact ⟨constant s,constant_pos hn,saving s⟩

theorem asymptotic (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (he : 0 < exponent p q r) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun B : ℝ => (#(triples p q r B) : ℝ) / B^(exponent p q r)) atTop (𝓝 C) := by
  obtain ⟨C,hC,δ,hδ,_,_,h⟩ := power_saving hp hq hr he
  exact ⟨C,hC,TruthMines.Core.NumberTheory.Campana.limit_of_saving hδ h⟩

end SphericalPoints
