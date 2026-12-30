module

public import TruthMines.Results.JacobianConsecutive.Limits
public import TruthMines.Results.JacobianConsecutive.Determinant


/-!
# Ascending from all roots to one strict face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- What is available on entering each child. -/
def Children (m : ℕ) (r s d : ℤ) (B : Polynomial K) (a : ℕ → K)
    (P Q H : LaurentPolyY K) : Prop :=
  ∀ {k : ℕ} {z : K} {u v I : ℤ} (t : Turn r s u v z), B.rootMultiplicity z = k →
    Branch m k u v d I (t.f P) (t.f Q) →
    Low m k u v d (defect (t.f P) (t.f Q) (t.f H)) →
    OnBranch m k u v d a (t.f P) (t.f Q) (t.f H)

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

theorem Turn.tight (t : Turn r s u v z) (ht : Tight m r s d (defect P Q H)) :
    Tight m u v d (defect (t.f P) (t.f Q) (t.f H)) := by
  rw [t.defect_eq]
  intro p hp
  obtain ⟨x,hx,y,hy,rfl,_⟩ := exists_add_of_mem_support_mul hp
  have hb : Bound r s (limit m r s d / 2) (defect P Q H) := by
    intro q hq
    have := ht q hq
    omega
  have hl := t.bl x hx
  have hh := t.push hb y hy
  rw [weight_add,limit,t.sum]
  unfold limit at hh
  omega

theorem Turn.missing {F : LaurentPolyY K} {w : ℤ} (t : Turn r s u v z)
    (h : Bound r s w F) (hn : face r s w F ≠ 0) :
    ∃ i, (i,(face r s w F).rootMultiplicity z) ∈ (t.f F).coeff.support ∧
      u*i+v*(face r s w F).rootMultiplicity z = w := by
  have he : face u v w (t.f F) ≠ 0 := by
    rw [t.leading h,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact hn
  apply first_point he
  rw [t.leading h,Polynomial.rootMultiplicity_eq_natTrailingDegree]

variable [CharZero K] [IsAlgClosed K]

theorem Stage.tight (h : Stage m b r s d P Q B) (down : Children m r s d B a P Q H)
    (hl : Short r s (limit m r s d) ((m:ℤ)*b-1) (defect P Q H)) :
    Tight m r s d (defect P Q H) := by
  intro p hp
  by_contra! hh
  let F := defect P Q H
  let w := vWeight r s F
  have hw : limit m r s d < 2*w :=
    hh.trans_le (mul_le_mul_of_nonneg_left (weight_le_vWeight hp) (by decide))
  have ht : Bound r s w F := exact_limit _ _ _
  have hn : face r s w F ≠ 0 := exact_face h.hr.ne' s (by intro e;change p ∈ F.coeff.support at hp;simp [e] at hp)
  have hd := hl hw ht hn
  rw [← Nat.cast_mul] at hd
  obtain ⟨z,hz⟩ := h.missing hw ht hn (by omega)
  have hk : 0 < B.rootMultiplicity z := Nat.pos_of_mul_pos_left (by omega : 0 < m*B.rootMultiplicity z)
  obtain ⟨u,v,I,t,hc⟩ := h.follow rfl hk
  let G := defect (t.f P) (t.f Q) (t.f H)
  have hg : Bound u v (s-v+w) G := by
    unfold G
    rw [t.defect_eq]
    exact t.bl.mul (t.push ht)
  have he : face u v (s-v+w) G = (face r s w F).comp (Polynomial.X + Polynomial.C z) := by
    unfold G
    rw [t.defect_eq,t.bl.face_mul (t.push ht),t.fl,one_mul,t.leading ht]
  have hx : face u v (s-v+w) G ≠ 0 := by
    rw [he,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact hn
  obtain ⟨i,hi,hi'⟩ := first_point hx (show _ = (face r s w F).rootMultiplicity z by
    rw [he,Polynomial.rootMultiplicity_eq_natTrailingDegree])
  have hy : weight u v (i,(face r s w F).rootMultiplicity z) = s-v+w := hi'
  have ha : Low m (B.rootMultiplicity z) u v d G :=
    fun q hq _ => ⟨_,hi,(hg _ hq).trans_eq hy.symm,hz⟩
  have hq := (down t rfl hc ha).tight _ hi
  rw [hy,limit,t.sum] at hq
  unfold limit at hw
  omega

theorem Stage.powers (h : Stage m b r s d P Q B) (down : Children m r s d B a P Q H)
    (ht : Tight m r s d (defect P Q H)) : FacePowers m b r s d a P Q H := by
  intro R J c i he hl p hp
  by_contra! hh
  let w := vWeight r s R
  have hw : m*d < w := hh.trans_le (weight_le_vWeight hp)
  have hb : Bound r s w R := exact_limit _ _ _
  have hn : face r s w R ≠ 0 := exact_face h.hr.ne' s (by intro e;simp [e] at hp)
  have hd := hl (by omega : 2*(m*d) < 2*w) hb hn
  rw [← Nat.cast_mul,← h.dp,Nat.cast_lt] at hd
  obtain ⟨z,hz⟩ := missing_order hd
  rw [h.fp.mult h.hb] at hz
  have hk : 0 < B.rootMultiplicity z := Nat.pos_of_mul_pos_left (by omega : 0 < m*B.rootMultiplicity z)
  obtain ⟨u,v,I,t,hc⟩ := h.follow rfl hk
  have low : Low m (B.rootMultiplicity z) u v d (defect (t.f P) (t.f Q) (t.f H)) :=
    fun q hq hx => (hx.not_ge (t.tight ht q hq)).elim
  obtain ⟨j,hj,hj'⟩ := t.missing hb hn
  have hy : weight u v (j,(face r s w R).rootMultiplicity z) = w := hj'
  have hx := congrArg t.f he
  rw [map_pow,work_map m a P Q H t.f t.constants,map_add,map_mul,map_sub,t.constants] at hx
  have h₀ : Witness u v (2*(m*d)) ((m:ℤ)*B.rootMultiplicity z) (t.f R) := by
    intro q hq _
    exact ⟨_,hj,(t.push hb q hq).trans_eq hy.symm,by rw [← Nat.cast_mul];exact_mod_cast hz⟩
  have h₁ := (down t rfl hc low).powers hx h₀ _ hj
  exact hw.not_ge (hy ▸ h₁)

end
end TruthMines.JacobianConsecutive
