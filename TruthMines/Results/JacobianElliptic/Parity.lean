module

public import TruthMines.Results.JacobianElliptic.Pair

/-!
# The even and odd orders of X powers and multiples by Y
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {L R : Plane K → ℤ} {c d m n : ℤ}

namespace Compatible

theorem even_order (w : Compatible P L R) (hc : 0<c) (hd : 0<d) (hx : x≠0)
    (hv : Values L R c d x 2) {A : Polynomial (ground P)}
    (ha : Polynomial.aeval x A≠0) : ∃ i : ℕ, Values L R c d (Polynomial.aeval x A) (2*i) := by
  have hp (i : ℕ) : Values L R c d (x^i) (2*i) := by
    induction i with
    | zero =>
      rw [pow_zero,Nat.cast_zero,mul_zero]
      simpa only [Values,zero_mul] using w.base (ground P).one_mem one_ne_zero
    | succ i ih =>
      rw [pow_succ]
      unfold Values
      rw [w.left (pow_ne_zero _ hx) hx,w.right (pow_ne_zero _ hx) hx,ih.1,ih.2,hv.1,hv.2,
        Nat.cast_succ]
      constructor <;> ring
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self A.natDegree)] at ha ⊢
  obtain ⟨i,_,hi⟩ := w.choose_sum hc hd (f:=fun i => A.coeff i • x^i) (by
    intro i _ h
    rw [Algebra.smul_def] at h ⊢
    have hz := left_ne_zero_of_mul h
    obtain ⟨h₁,h₂⟩ := w.base (x:=algebraMap (ground P) (Plane K) (A.coeff i)) (A.coeff i).property hz
    unfold Values
    rw [w.left hz (pow_ne_zero _ hx),w.right hz (pow_ne_zero _ hx),h₁,h₂,zero_add,zero_add]
    exact hp i) ha
  exact ⟨i,hi⟩

theorem ring_values (w : Compatible P L R) (hc : 0<c) (hd : 0<d)
    (hx : x≠0) (hy : y≠0) (hv : Values L R c d x 2) (hw : Values L R c d y 3)
    (hr : RegularAt P x y u) (hu : u≠0) : ∃ n : ℤ, Values L R c d u n := by
  obtain ⟨A,B,rfl⟩ := hr
  by_cases h : Polynomial.aeval x B=0
  · rw [h,zero_mul,add_zero] at hu ⊢
    obtain ⟨i,hi⟩ := w.even_order hc hd hx hv hu
    exact ⟨_,hi⟩
  obtain ⟨i,hi⟩ := w.even_order hc hd hx hv h
  have hh : Values L R c d (Polynomial.aeval x B*y) (2*i+3) := by
    unfold Values
    rw [w.left h hy,w.right h hy,hi.1,hi.2,hw.1,hw.2]
    constructor <;> ring
  by_cases e : Polynomial.aeval x A=0
  · rw [e,zero_add]
    exact ⟨_,hh⟩
  obtain ⟨j,hj⟩ := w.even_order hc hd hx hv e
  rcases w.choose hc hd e (mul_ne_zero h hy) hj hh (by omega) with h'|h'
  · exact ⟨_,h'⟩
  exact ⟨_,h'⟩

theorem field_values (w : Compatible P L R) (f : Model P a b x y t)
    (hc : 0<c) (hd : 0<d) (hv : Values L R c d x 2) (hw : Values L R c d y 3)
    (hu : u≠0) : ∃ n : ℤ, Values L R c d u n := by
  obtain ⟨z,v,hz,hv',hn,he⟩ := f.quotient u
  have e := (eq_div_iff hn).mp he
  have hn' : z≠0 := e ▸ mul_ne_zero hu hn
  obtain ⟨i,hi⟩ := w.ring_values hc hd f.xn f.yn hv hw hz hn'
  obtain ⟨j,hj⟩ := w.ring_values hc hd f.xn f.yn hv hw hv' hn
  rw [← e] at hi
  obtain ⟨h₁,h₂⟩ := hi
  rw [w.left hu hn,hj.1] at h₁
  rw [w.right hu hn,hj.2] at h₂
  exact ⟨i-j,by rw [sub_mul];linear_combination h₁,by rw [sub_mul];linear_combination h₂⟩

end Compatible

end
end TruthMines.JacobianElliptic
