module

public import TruthMines.Results.JacobianConsecutive.Polynomial
public import TruthMines.Results.JacobianConsecutive.Crossing


/-!
# Transverse division without new denominators
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Ordinary y-division with a scalar leading coefficient. -/
def Divided (n : ℕ) (T F : LaurentPolyY K) : Prop :=
  ∃ J R, F = T*J+R ∧ Regular J ∧ Regular R ∧ Bound 0 1 ((n:ℤ)-1) R

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

theorem Divided.add (hf : Divided n T F) (hg : Divided n T G) : Divided n T (F+G) := by
  obtain ⟨J,R,rfl,hj,hr,h₁⟩ := hf
  obtain ⟨U,V,rfl,hu,hv,h₂⟩ := hg
  exact ⟨J+U,R+V,by ring,hj.add hu,hr.add hv,h₁.add h₂⟩

theorem Divided.sum {ι : Type*} (s : Finset ι) {f : ι → LaurentPolyY K}
    (h : ∀ i ∈ s, Divided n T (f i)) : Divided n T (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,0,by simp,bound_zero _ _ _,bound_zero _ _ _,bound_zero _ _ _⟩
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self _ _)).add
      (ih fun i hi => h _ (Finset.mem_cons_of_mem hi))

theorem regular_monom {x : ℤ} (hx : 0 ≤ x) (j : ℕ) (c : K) :
    Regular (monom x j c) := (bound_monom _ _ _ _ _).weaken (by simp [hx])

private theorem divide_monom (h : PureTop n T) {x : ℤ} (hx : 0 ≤ x)
    (j : ℕ) (c : K) : Divided n T (monom x j c) := by
  induction j using Nat.strong_induction_on generalizing x c with
  | h j ih =>
    rcases lt_or_ge j n with hl|hl
    · exact ⟨0,monom x j c,by rw [mul_zero,zero_add],bound_zero _ _ _,regular_monom hx _ _,
        (bound_monom _ _ _ _ _).weaken (by simp;omega)⟩
    let a := T.coeff (0,n)
    let Z := monom x (j-n) (c/a)
    let U := monom 0 n a
    have hz : Regular Z := regular_monom hx _ _
    have hu : Regular U := regular_monom le_rfl _ _
    have he : U*Z = monom x j c := by
      rw [show U=monom 0 n a by rfl,show Z=monom x (j-n) (c/a) by rfl,monom_mul_monom,
        zero_add,Nat.add_sub_of_le hl,mul_div_cancel₀ _ (show a ≠ 0 from h.tip)]
    have hr : Regular ((U-T)*Z) := regular_mul (hu.sub h.reg) hz
    have hb : Bound 0 1 ((j:ℤ)-1) ((U-T)*Z) := by
      apply (h.rest.mul (bound_monom _ _ _ _ _)).weaken
      rw [Nat.cast_sub hl]
      linarith
    have hd : Divided n T ((U-T)*Z) := by
      rw [eq_sum_support ((U-T)*Z)]
      apply Divided.sum
      intro p hp
      have hw := hb p hp
      simp only [weight,zero_mul,one_mul,zero_add] at hw
      exact ih p.2 (by omega) (reg_iff.mp hr _ hp) _
    obtain ⟨J,R,he',hj,hR,hb'⟩ := hd
    exact ⟨Z+J,R,by linear_combination he' - he,hz.add hj,hR,hb'⟩

theorem PureTop.divide (h : PureTop n T) (hf : Regular F) : Divided n T F := by
  rw [eq_sum_support F]
  apply Divided.sum
  exact fun p hp => divide_monom h (reg_iff.mp hf _ hp) _ _

theorem short_at_start {w N : ℤ} (h : Bound 0 1 (N-1) F) :
    Short 1 1 w N F := by
  intro t _ _ ht
  obtain ⟨i,hi,_⟩ := top_point ht
  have hw := h _ hi
  simp only [weight,zero_mul,one_mul,zero_add] at hw
  omega

end
end TruthMines.JacobianConsecutive
