module

public import TruthMines.Results.JacobianIntermediate.Residue

/-!
# Normalizing a nonzero residue to one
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

theorem Larger.shift (h : Larger P Q x) : Larger P Q (x-1) := h.sub (ground P).one_mem

namespace Pole
variable (L : Pole P Q)

theorem adjust [CharZero K] (h : Larger P Q x) (h₀ : L.order x=0) :
    ∃ y ∈ ground P, y≠0 ∧ L.order (x/y-1)<0 := by
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction h.ne
  let M := L.lens
  obtain ⟨a,ha,h₁⟩ := M.matching hf
  obtain ⟨b,hb,h₂⟩ := M.matching hg
  let A := Polynomial.aeval P a
  let B := Polynomial.aeval P b
  have ha' := M.base_ne ha
  have hb' := M.base_ne hb
  let y := inc A/inc B
  have hy : y ∈ ground P := (ground P).div_mem (base_mem P a) (base_mem P b)
  have hn : y≠0 := div_ne_zero (inc_ne ha') (inc_ne hb')
  refine ⟨y,hy,hn,?_⟩
  have e : x/y-1=inc (F*B-G*A)/inc (G*A) := by
    have e' : x/y=inc (F*B)/inc (G*A) := by
      rw [he,div_eq_mul_inv (inc F/inc G),show y=inc A/inc B by rfl,
        inv_div,div_mul_div_comm,map_mul,map_mul]
    rw [map_sub,sub_div,← e',div_self (inc_ne (mul_ne_zero hg ha'))]
  have hne : F*B-G*A≠0 := by
    intro he'
    exact (h.div hy hn).shift.ne (by rw [e,he',map_zero,zero_div])
  rw [L.order_eq hf hg he] at h₀
  have ht : M.wt F=M.wt G := sub_eq_zero.mp h₀
  rw [L.order_eq hne (mul_ne_zero hg ha') e,sub_neg]
  refine M.cancel (mul_ne_zero hf hb') (mul_ne_zero hg ha') ?_ ?_ hne
  · rw [M.wt_mul hf hb',M.wt_mul hg ha',ht]
    rw [M.base_wt hb,M.base_wt ha]
  rw [M.init_mul hf hb',M.init_mul hg ha']
  rw [h₁,h₂,mul_comm]

theorem inverse_at_one (h : Larger P Q x) (h₀ : L.order x=0) :
    L.order (x⁻¹-1)=L.order (x-1) := by
  have e : x⁻¹-1=(x-1)/(-x) := by
    rw [div_neg,sub_div,div_self h.ne,one_div,neg_sub]
  have hn : L.order (-x)=0 := by
    obtain ⟨F,G,hf,hg,_,he⟩ := fraction h.ne
    rw [L.order_eq hf hg he] at h₀
    rw [L.order_eq (neg_ne_zero.mpr hf) hg (by rw [map_neg,neg_div,he])]
    change L.weight.val (-F)-L.weight.val G=0
    rw [L.weight.neg hf]
    exact h₀
  rw [e,order,L.weight.rat_div h.shift.ne (neg_ne_zero.mpr h.ne)]
  exact sub_eq_self.mpr hn

end Pole

end
end TruthMines.JacobianIntermediate
