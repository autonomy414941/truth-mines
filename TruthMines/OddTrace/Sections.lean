module

public import TruthMines.OddTrace.Divisors

/-!
# Principal ideals cut out by the two pencils

Substitution of a polynomial for the ordinate reduces divisibility
by the corresponding section to polynomial divisibility. For the
hyperelliptic pencil we can work directly with both coordinates.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Branch

variable {k : Type*} [Field k] {g σ : k}

def substY (q : k[X]) (f : Coord g σ) := f.re + f.im*q

def line (g σ : k) (q : k[X]) : Coord g σ := ordinate g σ - base g σ q

theorem line_mem (q : k[X]) (f : Coord g σ) :
    f ∈ principal (line g σ q) ↔ branch g σ - q^2 ∣ substY q f := by
  rw [principal,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z.im,?_⟩
    simp [substY,line,ordinate,base]
    ring
  · rintro ⟨z,hz⟩
    refine ⟨⟨f.im+q*z,z⟩,?_⟩
    unfold substY at hz
    apply QuadraticAlgebra.ext
    · simp [line,ordinate,base]
      linear_combination hz
    · simp [line,ordinate,base]

theorem base_mem (q : k[X]) (f : Coord g σ) :
    f ∈ principal (base g σ q) ↔ q ∣ f.re ∧ q ∣ f.im := by
  rw [principal,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z.re,by simp [base]⟩,⟨z.im,by simp [base]⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨u,v⟩,?_⟩
    ext <;> simp [base,hu,hv]

theorem hyper_product [CharZero k] (p : Surface g σ) :
    ideal p * ideal p.reverse = principal (base g σ (X-C p.x)) := by
  rw [Ideal.mul_eq_inf_of_isCoprime (coprime (Ne.symm p.reverse_ne))]
  ext f
  rw [base_mem,dvd_iff_isRoot,dvd_iff_isRoot]
  change eval p f = 0 ∧ eval p.reverse f = 0 ↔
    f.re.eval p.x = 0 ∧ f.im.eval p.x = 0
  rw [eval_formula,eval_formula]
  change _ ∧ f.re.eval p.x + f.im.eval p.x*(-p.y) = 0 ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨by linear_combination (h₁+h₂)/2,?_⟩
    apply (mul_eq_zero.mp _).resolve_right p.nz
    linear_combination (h₁-h₂)/2
  · rintro ⟨h₁,h₂⟩
    simp [h₁,h₂]

end Divisors

end Twist

end

end TruthMines.OddTrace
