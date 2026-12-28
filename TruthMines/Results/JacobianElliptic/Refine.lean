module

public import TruthMines.Results.JacobianElliptic.Smooth

/-!
# A secondary order on initial forms and its extension to fractions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {W : WeightFn (MvPolynomial (Fin 2) K)} {S : MvPolynomial (Fin 2) K → ℤ}

/-- The primary weight decides first. If tied, use the indicated order. -/
structure Refines {R : Type*} [CommRing R] [IsDomain R] (W : WeightFn R) (S : R → ℤ) : Prop where
  mul : ∀ {a b}, a≠0 → b≠0 → S (a*b)=S a+S b
  add : ∀ {a b}, a≠0 → b≠0 → (W.val b<W.val a ∨ W.val b=W.val a ∧ S b<S a) →
    a+b≠0 ∧ W.val (a+b)=W.val a ∧ S (a+b)=S a

namespace Refines
variable (p : Refines W S)
include p

theorem unique (x : Plane K) :
    ∃ a : ℤ, ∀ F G : MvPolynomial (Fin 2) K, F≠0 → G≠0 → x=inc F/inc G → a=S F-S G := by
  by_cases hx : x=0
  · refine ⟨0,fun F G hf hg e => ?_⟩
    exact (div_ne_zero (inc_ne hf) (inc_ne hg) (e.symm.trans hx)).elim
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  refine ⟨S F-S G,?_⟩
  intro X Y hh hy hy'
  have e := (div_eq_div_iff (inc_ne hg) (inc_ne hy)).mp (he.symm.trans hy')
  have hxy : F*Y=X*G := inc_inj (by rw [map_mul,map_mul,e])
  have h := congrArg S hxy
  rw [p.mul hf hy,p.mul hh hg] at h
  omega

def extend (x : Plane K) := (p.unique x).choose

theorem div (hf : F≠0) (hg : G≠0) (he : x=inc F/inc G) :
    p.extend x=S F-S G := (p.unique x).choose_spec F G hf hg he

theorem on_inc (hf : F≠0) : p.extend (inc F)=S F := by
  have h := p.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  rw [p.div hf one_ne_zero (by rw [map_one,div_one])]
  omega

theorem field : Refines (liftWeight W) p.extend := by
  constructor
  · intro x y hx hy
    obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
    obtain ⟨U,V,hu,hv,_,he'⟩ := fraction hy
    rw [p.div (mul_ne_zero hf hu) (mul_ne_zero hg hv) (by
      rw [he,he',div_mul_div_comm,map_mul,map_mul]),p.div hf hg he,p.div hu hv he',
      p.mul hf hu,p.mul hg hv]
    omega
  intro x y hx hy h
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  obtain ⟨U,V,hu,hv,_,he'⟩ := fraction hy
  have eq : x+y=inc (F*V+U*G)/inc (G*V) := by
    rw [he,he',map_add,map_mul,map_mul,map_mul,div_add_div _ _ (inc_ne hg) (inc_ne hv),
      mul_comm (inc G) (inc U)]
  change W.rat y<W.rat x ∨ W.rat y=W.rat x ∧ p.extend y<p.extend x at h
  rw [W.rat_eq hf hg he,W.rat_eq hu hv he',p.div hf hg he,p.div hu hv he'] at h
  obtain ⟨hn,hw,hs⟩ := p.add (mul_ne_zero hf hv) (mul_ne_zero hu hg)
    (by rw [W.mul hf hv,W.mul hu hg,p.mul hf hv,p.mul hu hg];omega)
  have hd := mul_ne_zero hg hv
  refine ⟨by rw [eq];exact div_ne_zero (inc_ne hn) (inc_ne hd),?_,?_⟩
  · change W.rat _=W.rat _
    rw [W.rat_eq hn hd eq,W.rat_eq hf hg he,hw,W.mul hf hv,W.mul hg hv]
    omega
  rw [p.div hn hd eq,p.div hf hg he,hs,p.mul hf hv,p.mul hg hv]
  omega

end Refines

end
end TruthMines.JacobianElliptic
