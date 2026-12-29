module

public import TruthMines.Results.SquarefulTriples.CoprimeZeta

/-!
# An explicit finite formula for each conic density

The arithmetic data required are the three binary quadratic congruences
at the cubed labels. There is no choice of rational point in this formula.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form}

def localProduct (f : Form) := ∏ p ∈ f.odds, ((p : ℝ)/(p+1))

def coprimeProduct (f : Form) := ∏ p ∈ f.odds, (1-1/(p:ℝ)^2)

lemma odd_factor {p : ℕ} (hp : p.Prime) :
    (1-1/(p:ℝ)) = ((p : ℝ)/(p+1))*(1-1/(p:ℝ)^2) := by
  have := hp.pos
  field_simp
  ring

lemma odd_factorization (f : Form) : f.oddDensity = f.localProduct * f.coprimeProduct := by
  rw [oddDensity,localProduct,coprimeProduct,← prod_mul_distrib]
  exact prod_congr rfl fun _ hp => odd_factor (mem_odds.mp hp).2.1

lemma coprimeProduct_pos (f : Form) : 0 < f.coprimeProduct := by
  refine prod_pos fun p hp => ?_
  have ht : 1 < (p:ℝ) := by exact_mod_cast (mem_odds.mp hp).2.1.one_lt
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact one_lt_pow₀ ht (by decide)

lemma series_weight (f : Form) : 8 * series (2*f.weight) = π^2 * f.coprimeProduct := by
  have h : (2*f.weight).primeFactors = insert 2 f.odds := by
    ext p
    rw [mem_insert,mem_odds,Nat.mem_primeFactors]
    have := f.weight_pos
    by_cases h : p = 2
    · subst p
      simp [Nat.prime_two,this.ne']
    have hh : p.Prime → ¬p ∣ 2 :=
      fun hp hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    simp only [h,ne_eq,not_false_eq_true,true_and,false_or]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨hp,(hp.dvd_mul.mp hd).resolve_left (hh hp)⟩,
      fun ⟨hp,hd⟩ => ⟨hp,dvd_mul_of_dvd_right hd _,by positivity⟩⟩
  rw [series_factors (Nat.mul_pos (by decide) f.weight_pos),h,prod_insert (show 2 ∉ f.odds from notMem_erase _ _)]
  unfold coprimeProduct
  norm_num
  ring

theorem coefficient_eq (hf : f.Reduced) (h : f.Coprime) :
    f.coefficient = (Nat.card (Roots f.cube) : ℝ) * f.parityFactor * f.localProduct /
      (π * √((f.weight : ℝ)^3)) := by
  have he := Slope.mass_identity h hf
  rw [mul_comm 8,mul_assoc,f.series_weight,rootMass,f.odd_factorization] at he
  have := pi_pos
  have := f.coprimeProduct_pos
  have := f.weight_pos
  apply mul_right_cancel₀ (show π^2 * f.coprimeProduct ≠ 0 by positivity)
  rw [he]
  field_simp

lemma coefficient_zero (h : ¬(f.Reduced ∧ f.Coprime)) : f.coefficient = 0 := by
  by_cases hf : f.Reduced
  · have hs (X : ℝ) : f.points X = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ hp =>
        h ⟨hf,valid_coprime (f.mem_points.mp hp).1⟩
    have ht : Tendsto f.signedMass atTop (𝓝 0) := by
      have he : f.signedMass = fun _ => 0 := by
        funext x
        simp [signedMass,hs]
      rw [he]
      exact tendsto_const_nhds
    linarith [tendsto_nhds_unique (mass_limit hf) ht]
  · simp [coefficient,hf]

end SquarefulTriples.Form
