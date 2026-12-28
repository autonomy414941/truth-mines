module

public import TruthMines.Results.JacobianElliptic.Model
public import TruthMines.Results.JacobianIntermediate.Residue

/-!
# Residues at a pole of the Keller mate
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable {W : WeightFn (Plane K)}

structure Reduces (P : MvPolynomial (Fin 2) K) (W : WeightFn (Plane K)) (x u : Plane K) :
    Prop where
  base : u∈ground P
  small : AtMost W (-1) (x-u)

theorem Reduces.bound (h : Reduces P W x u) (hw : OnFiber P W) : AtMost W 0 x := by
  simpa only [sub_add_cancel] using (h.small.weaken (by decide : (-1:ℤ)≤0)).add (hw.bound h.base)

theorem Reduces.mul (h : Reduces P W x u) (k : Reduces P W y v) (hw : OnFiber P W) :
    Reduces P W (x*y) (u*v) := by
  refine ⟨(ground P).mul_mem h.base k.base,?_⟩
  rw [show x*y-u*v=(x-u)*y+u*(y-v) by ring]
  exact (h.small.mul (k.bound hw)).add ((hw.bound h.base).mul k.small)

theorem Reduces.add (h : Reduces P W x u) (k : Reduces P W y v) :
    Reduces P W (x+y) (u+v) := by
  refine ⟨(ground P).add_mem h.base k.base,?_⟩
  rw [show x+y-(u+v)=(x-u)+(y-v) by ring]
  exact h.small.add k.small

theorem reduces_base (h : a∈ground P) : Reduces P W a a :=
  ⟨h,fun e => (e (sub_self _)).elim⟩

theorem Reduces.unique (h : Reduces P W x u) (k : Reduces P W x v) (hw : OnFiber P W) : u=v := by
  apply sub_eq_zero.mp
  apply hw.reduce ((ground P).sub_mem h.base k.base)
  rw [show u-v=(x-v)-(x-u) by ring]
  exact k.small.sub h.small

theorem pole_fiber [CharZero K] (L : Pole P Q) : OnFiber P (liftWeight L.weight) :=
  fun h₁ h₂ => L.base_order h₁ h₂

theorem pole_reduce [CharZero K] (L : Pole P Q) (hx : x≠0)
    (h : (liftWeight L.weight).val x≤0) : ∃ u, Reduces P (liftWeight L.weight) x u := by
  rcases lt_or_eq_of_le h with hl|h₀
  · exact ⟨0,(ground P).zero_mem,by rw [sub_zero];intro _;omega⟩
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  let M := L.lens
  obtain ⟨A,hA,h₁⟩ := M.matching hf
  obtain ⟨B,hB,h₂⟩ := M.matching hg
  let U := Polynomial.aeval P A
  let V := Polynomial.aeval P B
  have hu := M.base_ne hA
  have hv := M.base_ne hB
  refine ⟨inc U/inc V,(ground P).div_mem (base_mem P A) (base_mem P B),?_⟩
  have e : x-inc U/inc V=inc (F*V-G*U)/inc (G*V) := by
    rw [he,map_sub,map_mul,map_mul,map_mul,div_sub_div _ _ (inc_ne hg) (inc_ne hv)]
  intro hn
  have hne : F*V-G*U≠0 := fun hh => hn (by rw [e,hh,map_zero,zero_div])
  change L.order x=0 at h₀
  rw [L.order_eq hf hg he] at h₀
  have ht : M.wt F=M.wt G := sub_eq_zero.mp h₀
  have hc : M.wt (F*V-G*U)<M.wt (G*U) := by
    apply M.cancel (mul_ne_zero hf hv) (mul_ne_zero hg hu) _ _ hne
    · rw [M.wt_mul hf hv,M.wt_mul hg hu,ht,M.base_wt hA,M.base_wt hB]
    rw [M.init_mul hf hv,M.init_mul hg hu,h₁,h₂,mul_comm]
  change L.order _ ≤ -1
  rw [L.order_eq hne (mul_ne_zero hg hv) e]
  have hd : M.wt (G*V)=M.wt (G*U) := by
    rw [M.wt_mul hg hv,M.wt_mul hg hu,M.base_wt hA,M.base_wt hB]
  change M.wt (F*V-G*U)-M.wt (G*V)≤ -1
  omega

end
end TruthMines.JacobianElliptic
