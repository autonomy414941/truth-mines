module

public import TruthMines.Results.JacobianDoubleGap.Ascend
public import TruthMines.Results.JacobianDoubleGap.Third

/-!
# All powers on every fiber and the induction statements
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

/-- Bound remainders for arbitrary powers of the same polynomial on
all fibers of P, with incoming or outgoing transverse conditions. -/
def Incoming (m b : ℕ) (u v D : ℤ) (P Y : LaurentPolyY K) : Prop :=
  ∀ {R G : LaurentPolyY K} {c : K} {n : ℕ}, Y^n=(P-C c)*G+R →
    Witness u v (2*(m*D)) (m*b) R → Bound u v (m*D) R

def Outgoing (m b : ℕ) (r s d : ℤ) (P Y : LaurentPolyY K) : Prop :=
  ∀ {R G : LaurentPolyY K} {c : K} {n : ℕ}, Y^n=(P-C c)*G+R →
    Short r s (2*(m*d)) (m*b) R → Bound r s (m*d) R

theorem Entry.back_power (h : Entry m b u v D i P Q) (hr : 0<r)
    (hs : u*s<v*r) (he : r*i+s*b=d) (hf : Outgoing m b r s d P Y) :
    Incoming m b u v D P Y := by
  intro R G c n hx hl p hp
  have t := h.cross_fiber hr hs he
  have hb := hf hx (t.short hl)
  have ht := t.back hl (fun _ hy => mul_le_mul_of_nonneg_left (hb _ hy) (by decide)) _ hp
  omega

theorem Entry.back_first (h : Entry m b u v D i P Q) (hr : 0<r)
    (hs : u*s<v*r) (he : r*i+s*b=d)
    (hl : Witness u v (2*(m*D-v)) (m*b-1) F) (hf : Bound r s (m*d-s) F) :
    Bound u v (m*D-v) F := by
  intro p hp
  have ht := (h.cross₁ hr hs he).back hl
    (fun _ hy => mul_le_mul_of_nonneg_left (hf _ hy) (by decide)) _ hp
  omega

theorem Strict.lift_power [CharZero K] [IsAlgClosed K] (h : Strict m b r s d P Q B)
    (down : ∀ {k z u v a} (t : Turn r s u v z), B.rootMultiplicity z=k →
      Entry m k u v d a (t.f P) (t.f Q) → Incoming m k u v d (t.f P) (t.f Y)) :
    Outgoing m b r s d P Y := by
  intro R G c n he hl p hp
  by_contra! hh
  let w := vWeight r s R
  have hw : m*d<w := hh.trans_le (weight_le_vWeight hp)
  have hb : Bound r s w R := exact_limit _ _ _
  have hn : face r s w R ≠ 0 := exact_face h.hr.ne' s (by intro e;simp [e] at hp)
  have hd := hl (by omega : 2*(m*d)<2*w) hb hn
  rw [← Nat.cast_mul,← h.dp,Nat.cast_lt] at hd
  obtain ⟨z,hz⟩ := missing_order hd
  rw [h.fp.mult h.hb] at hz
  have hk : 0<B.rootMultiplicity z := Nat.pos_of_mul_pos_left
    (by omega : 0<m*B.rootMultiplicity z)
  obtain ⟨u,v,a,t,g⟩ := h.follow rfl hk
  obtain ⟨j,hj,hj'⟩ := t.missing hb hn
  have hy : weight u v (j,(face r s w R).rootMultiplicity z) = w := hj'
  have hx := congrArg t.f he
  rw [map_pow,map_add,map_mul,map_sub,t.constants] at hx
  have h₀ : Witness u v (2*(m*d)) (m*B.rootMultiplicity z) (t.f R) := by
    intro q hq _
    exact ⟨_,hj,(t.push hb q hq).trans_eq hy.symm,by rw [← Nat.cast_mul];exact_mod_cast hz⟩
  have h₁ := down t rfl g hx h₀ _ hj
  exact hw.not_ge (hy ▸ h₁)

end
end TruthMines.JacobianDoubleGap
