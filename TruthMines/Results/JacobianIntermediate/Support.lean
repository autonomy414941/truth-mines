module

public import TruthMines.Results.JacobianIntermediate.Presentation

/-!
# The evaluated denominator is supported on fibers
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {l i : ℕ} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}

private theorem vertical_of_primes (hv : V≠0)
    (h : ∀ E, Irreducible E → E ∣ V → Vertical P E) : Vertical P V := by
  induction V using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hv rfl).elim
  | unit u hu => exact vertical_unit _ hu
  | mul a i ha hi ih =>
    exact (h i hi (dvd_mul_right _ _)).mul
      (ih ha (fun e he hd => h e he (dvd_mul_of_dvd_right hd _)))

private theorem top_divisor (ht : A d≠0) (hr : IsRelPrime F G)
    (hi : Irreducible E) (hg : E ∣ G) (he : E ∣ form P A d F G) : Vertical P E := by
  rw [form,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one] at he
  have hs : E ∣ ∑ i ∈ Finset.range d, Polynomial.aeval P (A i) * F^i * G^(d-i) := by
    apply Finset.dvd_sum
    intro i hi'
    exact dvd_mul_of_dvd_right (hg.trans
      (dvd_pow_self G (Nat.sub_pos_of_lt (Finset.mem_range.mp hi')).ne')) _
  have h' := dvd_sub he hs
  rw [add_sub_cancel_left] at h'
  rcases hi.prime.dvd_or_dvd h' with hb|hb
  · exact ⟨_,ht,hb⟩
  exact (hi.not_isUnit (hr (hi.prime.dvd_of_dvd_pow hb) hg)).elim

theorem Presentation.vertical (h : Presentation P Q F G A B d)
    (hr : IsRelPrime F G) : Vertical P (form P B d F G) := by
  apply vertical_of_primes h.denominator
  intro E hi he
  obtain ⟨k,S,C,D,hs,hc⟩ := h.bezout
  have hh : E ∣ Polynomial.aeval P S*G^(k+d) := by rw [hc];exact dvd_mul_of_dvd_right he _
  rcases hi.prime.dvd_or_dvd hh with ha|hg
  · exact ⟨_,hs,ha⟩
  have hg' := hi.prime.dvd_of_dvd_pow hg
  rcases h.top with ht|ht
  · apply top_divisor ht hr hi hg'
    rw [h.equation]
    exact dvd_mul_of_dvd_right he _
  exact top_divisor ht hr hi hg' he

end
end TruthMines.JacobianIntermediate
