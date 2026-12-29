module

public import TruthMines.Results.JacobianElliptic.Flow

/-!
# Translation by a rational point preserves the differential and the field
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

theorem spans_of_mem (hg : Spans P x y) {U V : Plane K}
    (hm : ∀ L : IntermediateField K (Plane K), inc P∈L → U∈L → V∈L → x∈L ∧ y∈L) :
    Spans P U V := by
  let L := IntermediateField.adjoin K ({inc P,U,V} : Set (Plane K))
  have hp : inc P∈L := IntermediateField.subset_adjoin K _ (by simp)
  obtain ⟨hx,hy⟩ := hm L hp (IntermediateField.subset_adjoin K _ (by simp))
    (IntermediateField.subset_adjoin K _ (by simp))
  change L=⊤
  apply top_unique
  rw [← show IntermediateField.adjoin K ({inc P,x,y} : Set (Plane K))=⊤ from hg]
  apply IntermediateField.adjoin_le_iff.mpr
  intro t h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact hp
  · exact hx
  exact hy

theorem ground_sub {L : IntermediateField K (Plane K)} (hp : inc P∈L) : ground P≤L :=
  IntermediateField.adjoin_simple_le_iff.mpr hp

theorem translate_span {l X Y : Plane K} (hs : Spans P x y) (hu : u∈ground P)
    (hv : v∈ground P) (hn : x-u≠0) (hl : l=(y+v)/(x-u))
    (he : X=l^2-x-u) (hg : Y=v+l*(u-X)) (hx : X≠u) : Spans P X Y := by
  refine spans_of_mem hs ?_
  intro L hp hX hY
  have h₁ := ground_sub hp hu
  have h₂ := ground_sub hp hv
  have h₃ : l∈L := by
    have e : l=(v-Y)/(X-u) := (eq_div_iff (sub_ne_zero.mpr hx)).mpr (by rw [hg];ring)
    exact e.symm ▸ L.div_mem (L.sub_mem h₂ hY) (L.sub_mem hX h₁)
  have h₄ : x∈L := by
    have e : x=l^2-X-u := by rw [he];ring
    exact e.symm ▸ L.sub_mem (L.sub_mem (L.pow_mem h₃ 2) hX) h₁
  refine ⟨h₄,?_⟩
  have e : y=l*(x-u)-v := by rw [(eq_div_iff hn).mp hl,add_sub_cancel_right]
  rw [e]
  exact L.sub_mem (L.mul_mem h₃ (L.sub_mem h₄ h₁)) h₂

theorem translate_equation [CharZero K] {l X Y : Plane K} (f : Flow P a b x y t) (hu : u∈ground P) (hv : v∈ground P)
    (hc : v^2=u^3+a*u+b) (hs : x-u≠0) (hl : l=(y+v)/(x-u))
    (he : X=l^2-x-u) (hg : Y=v+l*(u-X)) :
    Y^2=X^3+a*X+b ∧ diff P X=t*Y := by
  have h₁ : l*(x-u)=y+v := (eq_div_iff hs).mp hl
  have h₂ : l*(y-v)=x^2+x*u+u^2+a := by
    apply mul_left_cancel₀ hs
    linear_combination (y-v)*h₁ + f.cubic - hc
  have h₃ : l^2*(X-u)-2*l*v=X^2+X*u+u^2+a := by
    rw [he]
    linear_combination l*h₁+h₂
  have h₄ : 2*diff P l=t*(x-X) := by
    apply mul_left_cancel₀ hs
    have hd := congrArg (diff P) h₁
    rw [diff_mul,diff_sub,diff_add,diff_base hu,diff_base hv,f.dx] at hd
    have hw := f.dy
    unfold slope at hw
    rw [he]
    linear_combination 2*hd+hw+t*l*h₁-t*h₂
  constructor
  · rw [hg]
    linear_combination (X-u)*h₃+hc
  rw [he,diff_sub,diff_sub,diff_sq,diff_base hu,f.dx,hg]
  linear_combination l*h₄+t*h₁

end
end TruthMines.JacobianElliptic
