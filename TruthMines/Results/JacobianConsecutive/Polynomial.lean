module

public import TruthMines.Results.JacobianConsecutive.Contact


/-!
# Ordinary polynomial support and the top transverse term
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Ordinary polynomials inside the Laurent ring. -/
abbrev Regular (F : LaurentPolyY K) : Prop := Bound (-1) 0 0 F

/-- The top pure y term has nonzero coefficient. -/
structure PureTop (n : ℕ) (F : LaurentPolyY K) : Prop where
  reg : Regular F
  total : Bound 1 1 n F
  tip : Tip 0 n F

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

theorem reg_iff : Regular F ↔ IsPolynomialSupport F := by
  constructor
  · intro h p hp
    have := h p hp
    simpa only [weight,neg_one_mul,zero_mul,add_zero,neg_nonpos] using this
  intro h p hp
  simpa only [weight,neg_one_mul,zero_mul,add_zero,neg_nonpos] using h p hp

theorem regular_mul (hf : Regular F) (hg : Regular G) : Regular (F*G) := by
  simpa only [add_zero] using hf.mul hg

theorem regular_bracket (hp : Regular P) (hq : Regular Q) : Regular (laurentBracket P Q) := by
  rw [← ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp hp),
      ← ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp hq),← ofPoly_jacobianBracket]
  exact reg_iff.mpr (isPolynomialSupport_ofPoly _)

theorem regular_val (hh : Regular H) (a : ℕ → K) (n : ℕ) : Regular (val n a H) :=
  (val_bound hh le_rfl _ _).weaken (by rw [mul_zero])

theorem regular_work (hp : Regular P) (hq : Regular Q) (hh : Regular H) :
    Regular (work m a P Q H) :=
  (hq.sub (regular_mul hp hh)).add (regular_val hh a _)

theorem PureTop.fiber (h : PureTop n P) (hn : 0 < n) (c : K) :
    PureTop n (P-C c) := by
  refine ⟨h.reg.sub (bound_C _ _ _),h.total.sub ((bound_C _ _ _).weaken (by omega)),?_⟩
  rw [Tip,coeff_sub,C_eq_monom,coeff_monom,ite_eq_right (by simp [hn.ne]),sub_zero]
  exact h.tip

theorem PureTop.deriv [CharZero K] (h : PureTop (n+1) P) : PureTop n (pderivY P) := by
  have hp : Bound 1 1 (↑n+1) P := by simpa only [Nat.cast_succ] using h.total
  refine ⟨(dy_limit h.reg).weaken (by decide),(dy_limit hp).weaken (by omega),?_⟩
  have hw : (1:ℤ)*0+1*↑(n+1:ℕ) = ↑n+1 := by simp
  have hc : (face 1 1 (↑n+1) P).coeff (n+1) ≠ 0 := by
    rw [coeff_face (by decide) hw]
    exact h.tip
  have ht : (face 1 1 (↑n+1-1) (pderivY P)).coeff n ≠ 0 := by
    rw [face_dy hp,Polynomial.coeff_derivative]
    exact mul_ne_zero hc (by exact_mod_cast Nat.succ_ne_zero n)
  rw [coeff_face (i:=0) (by decide) (by simp)] at ht
  exact ht

theorem PureTop.face (h : PureTop n F) :
    (JacobianF11.face 1 1 n F).natDegree = n := by
  apply h.tip.degree (by decide) (by simp)
  intro i j hj _
  have hl : 0 ≤ i := reg_iff.mp h.reg (i,j) hj
  have hw : 1*i+1*(j:ℤ) ≤ n := h.total _ hj
  omega

theorem PureTop.rest (h : PureTop n F) :
    Bound 0 1 ((n:ℤ)-1) (monom 0 n (F.coeff (0,n)) - F) := by
  rintro ⟨i,j⟩ hp
  rw [Finsupp.mem_support_iff,coeff_sub,coeff_monom] at hp
  split_ifs at hp with e
  · exact (hp (by rw [← e,sub_self])).elim
  have h₀ : (i,j) ∈ F.coeff.support := Finsupp.mem_support_iff.mpr fun t => hp (by rw [t,sub_self])
  have hi : 0 ≤ i := reg_iff.mp h.reg _ h₀
  have hw : 1*i+1*(j:ℤ) ≤ n := h.total _ h₀
  have : j < n := by
    by_contra! ht
    exact e (Prod.ext (by simp;omega) (by simp;omega))
  simp only [weight,zero_mul,one_mul,zero_add]
  omega

end
end TruthMines.JacobianConsecutive
