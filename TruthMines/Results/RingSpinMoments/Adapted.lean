module

public import TruthMines.Results.RingSpinMoments.Cone

/-! A chiral row test with nonzero angular projection. -/
@[expose] public noncomputable section
open Matrix Complex
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma select_screen {A : Potential} (h : ParallelLine A) (hA : Reversal A) :
    ∃ (τ ε : Bool) (a b : ℂ) (u z m : Vec) (r c : ℂ),
      c ≠ 0 ∧ NullFrame u z (direction ε) m ∧
      z = r • direction ε + c • tangent τ ε ∧
      alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z ∧
      jet (direction ε) (focus τ a b (along A z)) = 0 := by
  obtain ⟨τ,a,b,hab,hj⟩ := h.chiral hA
  obtain ⟨ε,he⟩ := choose_direction τ hab
  obtain ⟨hp,hq,hpq⟩ := plane_null τ a b
  let n := direction ε
  let P := planeOne τ a b
  let Q := planeTwo τ a b
  let z := (n ⬝ᵥ P) • Q - (n ⬝ᵥ Q) • P
  let c := sign ε * (n ⬝ᵥ P)^2
  let r := -sign ε * I * (n ⬝ᵥ P) * (a + sign ε*I*b)
  have hc : c ≠ 0 := mul_ne_zero (by cases ε <;> simp [sign]) (pow_ne_zero 2 he)
  have hn : n ⬝ᵥ n = 0 := by
    simpa only [Null,dotProduct,pow_two] using direction_null ε
  obtain ⟨hu,huz,hnz,hzz,halt⟩ := adapt_basis hp hq hpq hn he
  have hz : z = r • n + c • tangent τ ε := screen_decomposition τ ε a b
  obtain ⟨hnl,hll,_⟩ := tangent_pair (!τ) ε
  have hzl : z ⬝ᵥ tangent (!τ) ε ≠ 0 := by
    rw [hz, add_dotProduct, smul_dotProduct, smul_dotProduct, hnl,
      (tangent_pair τ ε).2.2, smul_zero, zero_add, smul_eq_mul]
    exact mul_ne_zero hc (by simp)
  obtain ⟨m,hm⟩ := NullFrame.complete hu huz hnz hzz _ hnl hll hzl
  exact ⟨τ,ε,a,b,_,z,m,r,c,hc,hm,hz,halt,hj _ z (direction_null ε) (direction_ne ε)
    (by rw [dotProduct_comm]; exact hnz)⟩

end Kelvin

end TruthMines.Results.RingSpinMoments
