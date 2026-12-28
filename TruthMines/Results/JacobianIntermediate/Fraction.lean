module

public import TruthMines.Results.JacobianIntermediate.Field
public import TruthMines.Results.JacobianIntermediate.Base

/-!
# Reduced fractions and the base field
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}

theorem reduced_at {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (f : R →+* Plane K) {r s : R} (hx : x≠0) (he : x=f r/f s) :
    ∃ a b : R, f a≠0 ∧ f b≠0 ∧ IsRelPrime a b ∧ x=f a/f b := by
  have hn := div_ne_zero_iff.mp (show f r/f s≠0 by rw [← he];exact hx)
  have hr : r≠0 := fun h => hn.1 (by rw [h,map_zero])
  obtain ⟨a,b,c,h,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors r hr s
  rw [map_mul,map_mul] at hn he
  exact ⟨a,b,right_ne_zero_of_mul hn.1,right_ne_zero_of_mul hn.2,h,
    he.trans (mul_div_mul_left _ _ (left_ne_zero_of_mul hn.1))⟩

theorem fraction (hx : x≠0) :
    ∃ F G : MvPolynomial (Fin 2) K, F≠0 ∧ G≠0 ∧ IsRelPrime F G ∧ x=inc F/inc G := by
  obtain ⟨F,G,_,he⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) x
  obtain ⟨F,G,hf,hg,hr,he⟩ := reduced_at inc hx he.symm
  exact ⟨F,G,(map_ne_zero_iff inc inc_inj).mp hf,(map_ne_zero_iff inc inc_inj).mp hg,hr,he⟩

theorem base_mem (P : MvPolynomial (Fin 2) K) (B : Polynomial K) :
    inc (Polynomial.aeval P B)∈ground P := by
  rw [← base_eval]
  apply (IntermediateField.mem_adjoin_simple_iff K _).mpr
  exact ⟨B,1,by rw [map_one,div_one]⟩

theorem base_fraction (hx : x≠0) (hh : x∈ground P) :
    ∃ a b : Polynomial K, a≠0 ∧ b≠0 ∧
      x=inc (Polynomial.aeval P a)/inc (Polynomial.aeval P b) := by
  obtain ⟨a,b,he⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp hh
  have hn := div_ne_zero_iff.mp (show Polynomial.aeval (inc P) a/Polynomial.aeval (inc P) b≠0
    by rw [← he];exact hx)
  refine ⟨a,b,fun h => hn.1 (by rw [h,map_zero]),fun h => hn.2 (by rw [h,map_zero]),?_⟩
  rwa [← base_eval,← base_eval]

theorem Lens.not_ground (L : Lens P Q) : inc Q ∉ ground P := by
  intro h
  obtain ⟨a,b,ha,hb,he⟩ := base_fraction (inc_ne L.q_ne) h
  have he' : Q*Polynomial.aeval P b=Polynomial.aeval P a :=
    inc_inj ((map_mul inc _ _).trans ((eq_div_iff (inc_ne (L.base_ne hb))).mp he))
  have hh := congrArg L.wt he'
  rw [L.wt_mul L.q_ne (L.base_ne hb),L.base_wt ha,L.base_wt hb,L.q_wt,add_zero] at hh
  exact L.pole.ne' hh

theorem Larger.div (h : Larger P Q x) (hy : y∈ground P) (hn : y≠0) :
    Larger P Q (x/y) := by
  refine ⟨?_,fun e => h.outside ?_⟩
  · apply (show generated P x ≤ generated P (x/y) from ?_) h.inside
    rw [generated,IntermediateField.adjoin_simple_le_iff]
    simpa only [div_mul_cancel₀ _ hn] using
      (generated P (x/y)).mul_mem (gen_var P (x/y)) (ground_le (x/y) hy)
  simpa only [div_mul_cancel₀ _ hn] using (generated P (inc Q)).mul_mem e (ground_le _ hy)

end
end TruthMines.JacobianIntermediate
