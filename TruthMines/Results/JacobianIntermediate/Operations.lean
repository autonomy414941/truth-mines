module

public import TruthMines.Results.JacobianIntermediate.Rational

/-!
# Fractional linear coordinate changes and their weights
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

namespace WeightFn
variable (W : WeightFn (MvPolynomial (Fin 2) K))

theorem rat_inv (hx : x≠0) : W.rat x⁻¹= -W.rat x := by
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  rw [W.rat_eq hf hg he,W.rat_eq hg hf (by rw [he,inv_div])]
  omega

theorem rat_div (hx : x≠0) (hy : y≠0) : W.rat (x/y)=W.rat x-W.rat y := by
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  obtain ⟨U,V,hu,hv,_,he'⟩ := fraction hy
  have h : x/y=inc (F*V)/inc (G*U) := by
    rw [he,he',div_eq_mul_inv (inc F/inc G),inv_div,div_mul_div_comm,map_mul,map_mul]
  rw [W.rat_eq hf hg he,W.rat_eq hu hv he',W.rat_eq (mul_ne_zero hf hv) (mul_ne_zero hg hu) h,
    W.mul hf hv,W.mul hg hu]
  omega

theorem rat_sub_one (hx : x≠0) (h : W.rat x≠0) :
    W.rat (x-1)=max (W.rat x) 0 := by
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  have hh : x-1=inc (F-G)/inc G := by
    rw [map_sub,sub_div,← he,div_self (inc_ne hg)]
  rw [W.rat_eq hf hg he] at h ⊢
  rcases lt_or_gt_of_ne h with hl|hl
  · obtain ⟨hn,hv⟩ := W.sub_eq hg hf (by omega)
    have hv' : W.val (F-G)=W.val G := by rw [← neg_sub,W.neg hn,hv]
    rw [W.rat_eq (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm) hg hh,hv']
    omega
  obtain ⟨hn,hv⟩ := W.sub_eq hf hg (by omega)
  rw [W.rat_eq hn hg hh,hv]
  omega

end WeightFn

namespace Pole

def order (L : Pole P Q) (x : Plane K) := L.weight.rat x

variable (L : Pole P Q)

theorem order_eq (hf : F≠0) (hg : G≠0) (he : x=inc F/inc G) :
    L.order x=L.wt F-L.wt G := L.weight.rat_eq hf hg he

theorem base_order [CharZero K] (hy : y∈ground P) (hn : y≠0) : L.order y=0 := by
  obtain ⟨a,b,ha,hb,he⟩ := base_fraction hn hy
  rw [L.order_eq (L.lens.base_ne ha) (L.lens.base_ne hb) he,L.base_wt ha,L.base_wt hb,sub_zero]

theorem divide_base [CharZero K] (hx : x≠0) (hy : y∈ground P) (hn : y≠0) :
    L.order (x/y)=L.order x := by
  change L.weight.rat (x/y)=_
  rw [L.weight.rat_div hx hn]
  change L.order x-L.order y=L.order x
  rw [L.base_order hy hn,sub_zero]

theorem subtract_one (hx : x≠0) (h : L.order x≠0) :
    L.order (x-1)=max (L.order x) 0 := L.weight.rat_sub_one hx h

theorem invert (hx : x≠0) : L.order x⁻¹= -L.order x := L.weight.rat_inv hx

end Pole

end
end TruthMines.JacobianIntermediate
