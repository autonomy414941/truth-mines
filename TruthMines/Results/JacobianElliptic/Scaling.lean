module

public import TruthMines.Results.JacobianElliptic.Model

/-!
# Rescaling a Weierstrass presentation
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {A B U V : Polynomial K} {c : K}

/-- Existence of a pair of generators with the specified coefficients. -/
def Presents (P : MvPolynomial (Fin 2) K) (a b : Plane K) : Prop :=
  4*a^3+27*b^2≠0 ∧ ∃ x y, y^2=x^3+a*x+b ∧ Spans P x y

theorem Presents.rescale (h : Presents P a b) (hm : t∈ground P) (hn : t≠0) :
    Presents P (t^4*a) (t^6*b) := by
  obtain ⟨hd,x,y,hxy,hg⟩ := h
  constructor
  · rw [show 4*(t^4*a)^3+27*(t^6*b)^2=t^12*(4*a^3+27*b^2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hn) hd
  refine ⟨t^2*x,t^3*y,?_,spans_of_mem hg ?_⟩
  · linear_combination t^6*hxy
  intro L hp hx hy
  have h := ground_sub hp hm
  have recover (z : Plane K) (n : ℕ) (hz : t^n*z∈L) : z∈L := by
    have e : t^n*z/t^n=z := (div_eq_iff (pow_ne_zero _ hn)).mpr (mul_comm _ _)
    exact e ▸ L.div_mem hz (L.pow_mem h n)
  exact ⟨recover x 2 hx,recover y 3 hy⟩

open Polynomial

/-- Evaluation of a univariate polynomial on the first coordinate. -/
def baseAt (P : MvPolynomial (Fin 2) K) : Polynomial K →+* Plane K :=
  inc.comp (aeval P).toRingHom

theorem baseAt_mem (P : MvPolynomial (Fin 2) K) (A : Polynomial K) :
    baseAt P A∈ground P := base_mem P A

theorem baseAt_ne (L : Lens P Q) (ha : A≠0) : baseAt P A≠0 := inc_ne (L.base_ne ha)

theorem clear_one (ha : a∈ground P) : ∃ A U, U≠0 ∧ baseAt P U*a=baseAt P A := by
  by_cases hn : a=0
  · exact ⟨0,1,one_ne_zero,by rw [hn,mul_zero,map_zero]⟩
  obtain ⟨A,U,_,_,he⟩ := base_fraction hn ha
  have hu := (div_ne_zero_iff.mp (he ▸ hn :
    inc (aeval P A)/inc (aeval P U)≠0)).2
  exact ⟨A,U,fun h => hu (by rw [h,map_zero,map_zero]),by
    rw [mul_comm];exact (eq_div_iff hu).mp he⟩

theorem Presents.polynomial (h : Presents P a b) (ha : a∈ground P) (hb : b∈ground P)
    (L : Lens P Q) : ∃ A B, Presents P (baseAt P A) (baseAt P B) := by
  obtain ⟨A,U,hu,he⟩ := clear_one ha
  obtain ⟨B,V,hv,hf⟩ := clear_one hb
  have hs := h.rescale (baseAt_mem P (U*V)) (baseAt_ne L (mul_ne_zero hu hv))
  refine ⟨(U*V)^3*V*A,(U*V)^5*U*B,?_⟩
  simp only [map_mul,map_pow,← he,← hf]
  rw [map_mul] at hs
  convert hs using 1 <;> ring

end
end TruthMines.JacobianElliptic
