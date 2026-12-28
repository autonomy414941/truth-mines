module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith

/-!
# First contact of two finite families of linear functions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open Classical

noncomputable section

variable {K : Type*} [Field K]

section
variable {ι : Type*} {A B : Finset ι} {l r : ι → ℤ} {p : ι}

/-- A term from the first family attains at least the entire second family. -/
def Wins (l r : ι → ℤ) (B : Finset ι) (p : ι) (x : ℚ) : Prop :=
  ∀ q ∈ B, x*(l q:ℚ)+r q ≤ x*(l p:ℚ)+r p

private def ratio (l r : ι → ℤ) (p q : ι) : ℚ :=
  ((r p:ℚ)-r q)/((l q:ℚ)-l p)

private theorem cutoff {q : ι} (h : l p < l q) (x : ℚ) :
    (x*(l q:ℚ)+r q ≤ x*(l p:ℚ)+r p ↔ x ≤ ratio l r p q) ∧
    (x*(l q:ℚ)+r q = x*(l p:ℚ)+r p ↔ x = ratio l r p q) := by
  have hd : 0 < (l q:ℚ)-l p := sub_pos.mpr (by exact_mod_cast h)
  rw [ratio,le_div_iff₀ hd,eq_div_iff hd.ne']
  constructor <;> constructor <;> intro <;> linarith

private theorem reach {x : ℚ} (h : Wins l r B p x) (hl : ∃ q ∈ B, l p<l q) :
    ∃ q ∈ B, l p < l q ∧ x ≤ ratio l r p q ∧ Wins l r B p (ratio l r p q) := by
  let C := B.filter fun q => l p < l q
  obtain ⟨q,hq,he⟩ := Finset.exists_min_image C (ratio l r p)
    (by obtain ⟨a,ha,hs⟩ := hl;exact ⟨a,Finset.mem_filter.mpr ⟨ha,hs⟩⟩)
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  have hx := (cutoff (r:=r) hq' x).1.mp (h _ hq)
  refine ⟨q,hq,hq',hx,?_⟩
  intro y hy
  rcases lt_or_ge (l p) (l y) with hi|hi
  · exact (cutoff hi _).1.mpr (he y (Finset.mem_filter.mpr ⟨hy,hi⟩))
  have hj : (l y:ℚ) ≤ l p := by exact_mod_cast hi
  linarith only [h y hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hj)]

/-- Starting from the left weight and moving toward the right, take the
first contact. Every winning term there touches a term with strictly
larger left weight. -/
theorem first_hit (hl : ∀ p ∈ A, ∃ q ∈ B, l p < l q)
    (hr : ∃ p ∈ A, ∀ q ∈ B, r q ≤ r p) :
    ∃ u v : ℤ, 0≤u ∧ 0<v ∧
      (∃ p ∈ A, ∀ q ∈ B, u*l q+v*r q ≤ u*l p+v*r p) ∧
      ∀ p ∈ A, (∀ q ∈ B, u*l q+v*r q ≤ u*l p+v*r p) →
        ∃ q ∈ B, u*l q+v*r q = u*l p+v*r p ∧ l p < l q := by
  classical
  let g (e : ι × ι) := ratio l r e.1 e.2
  let S := (A ×ˢ B).filter fun e => Wins l r B e.1 (g e)
  obtain ⟨p,hp,hs⟩ := hr
  have hw : Wins l r B p 0 := by
    intro q hq
    simpa using (show (r q:ℚ) ≤ r p by exact_mod_cast hs q hq)
  obtain ⟨q,hq,_,hz,hq'⟩ := reach hw (hl _ hp)
  have hm : (p,q) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hq'⟩
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S g ⟨_,hm⟩
  let x := g e
  have hx : 0 ≤ x := hz.trans (hmax _ hm)
  have hd : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have hh : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hv (i j : ι) : x.num*l i+(x.den:ℤ)*r i ≤ x.num*l j+(x.den:ℤ)*r j ↔
      x*(l i:ℚ)+r i ≤ x*(l j:ℚ)+r j := by
    have ht : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
    have hu : (x.num:ℚ) = (x.den:ℚ)*x := by rw [mul_comm];exact (div_eq_iff ht.ne').mp x.num_div_den
    rw [← mul_le_mul_iff_right₀ ht]
    exact_mod_cast (show ((x.num:ℚ)*l i+x.den*r i ≤ (x.num:ℚ)*l j+x.den*r j) ↔
      (x.den:ℚ)*(x*l i+r i) ≤ (x.den:ℚ)*(x*l j+r j) by rw [hu];constructor <;> intro <;> linarith)
  obtain ⟨he,hw⟩ := Finset.mem_filter.mp he
  refine ⟨x.num,x.den,hh,hd,⟨e.1,(Finset.mem_product.mp he).1,fun j hj =>
    (hv _ _).mpr (hw j hj)⟩,?_⟩
  intro i hi hi'
  have ht : Wins l r B i x := fun j hj => (hv _ _).mp (hi' _ hj)
  obtain ⟨j,hj,hlt,hx',hw'⟩ := reach ht (hl _ hi)
  have hx'' : x = ratio l r i j := le_antisymm hx' (hmax (i,j)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hw'⟩))
  have eq := (cutoff (r:=r) hlt x).2.mpr hx''
  exact ⟨j,hj,le_antisymm (hi' j hj) ((hv _ _).mpr eq.ge),hlt⟩

end

end
end TruthMines.JacobianIntermediate
