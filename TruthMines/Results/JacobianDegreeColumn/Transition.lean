module

public import TruthMines.Results.JacobianDegreeColumn.Arithmetic
public import TruthMines.Results.JacobianDegreeColumn.Selection
public import TruthMines.Results.JacobianDegreeColumn.Cut
public import TruthMines.Results.JacobianDegreeColumn.Guard


/-!
# Closing both proper transitions of the verified invariant
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {m n j b k R E D : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {r₀ s₀ s : ℤ}

theorem zero_index (hw : D+R*j = E*b) (hl : k < b) (hk : D < E*k)
    (hs : R ∣ b-k) : ∃ l, R*l+D = E*k := by
  obtain ⟨u,hu⟩ := hs
  have h : R ∣ E*k-D := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_sub hk.le,Nat.cast_mul]
    have hv : (b : ℤ)-k = (R : ℤ)*u := by
      rw [← Nat.cast_sub hl.le,hu,Nat.cast_mul]
    have ht : (D : ℤ)+R*j = (E : ℤ)*b := by exact_mod_cast hw
    refine ⟨j-(E : ℤ)*u,?_⟩
    linear_combination -ht - (E : ℤ)*hv
  obtain ⟨l,he⟩ := h
  exact ⟨l,by omega⟩

private theorem gcd_weights (hg : Int.gcd R s = 1) (he : (R : ℤ)+s = E) :
    Nat.gcd E R = 1 := by
  rw [← Int.gcd_natCast_natCast,← he,Int.gcd_comm,add_comm,Int.gcd_add_self_right]
  exact hg

variable [CharZero K] [IsAlgClosed K]

theorem transition (hev : Even m) (hrel : n+1 = 3*m)
    (v : Vertex r₀ s₀ ((b : ℤ)-j) b m n P Q)
    (mg : Guard j b r₀ s₀ m P Q) (mk : marked j b = true)
    (h : Chart R s D m n P Q B) (he : (R : ℤ)+s = E)
    (hb : B.natDegree = b) (hw : D+R*j = E*b)
    {z : K} (hz : B.rootMultiplicity z = k) (hk : D < E*k) (hl : k < b)
    (ht : Route R E D b k z) :
    ∃ l r s, ∃ U V : LaurentPolyY K, marked l k = true ∧ Guard l k r s m U V ∧
      Vertex r s ((k : ℤ)-l) k m n U V := by
  have hr : 0 < R := by exact_mod_cast h.hr
  have hd : 0 < D := by exact_mod_cast h.hd
  have hp : 0 < k := Nat.pos_of_mul_pos_left (hd.trans hk)
  have hg := gcd_weights h.hg he
  obtain ⟨hdj,hn⟩ := h.proper (z := z) he hb hw (by rwa [hz]) (by rwa [hz])
  rcases ht with ⟨rfl,ha,hs⟩|⟨hne,hc,hh⟩
  · have hrb := (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hs).trans (Nat.sub_le b k)
    obtain ⟨l,heq⟩ := zero_index hw hl hk hs
    rcases mark_step mk hd hdj hn hr hrb hw hg hp hl hk (.inl ⟨ha,heq⟩) with ok|bad
    · have hw' : (R : ℤ)*l+D = (E : ℤ)*k := by exact_mod_cast heq
      refine ⟨l,_,_,P,Q,ok.1,fun a b => (ok.2 ⟨a,b⟩).elim,h.at_zero ?_ hz⟩
      linear_combination -hw' + (k : ℤ)*he
    rcases bad with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact (by decide : ¬ 7 ∣ 21 - (3 : ℕ)) hs |>.elim
  have hrb := (Nat.le_mul_of_pos_right R hp).trans hc
  let l := E*k-D
  have heq : l+D = E*k := Nat.sub_add_cancel hk.le
  rcases mark_step mk hd hdj hn hr hrb hw hg hp hl hk (.inr ⟨⟨hc,hh⟩,heq⟩) with ok|bad
  · have hw' : (l : ℤ)+D = (E : ℤ)*k := by exact_mod_cast heq
    have hu : 1*((k : ℤ)-l)+(R+s-1)*k = D := by
      linear_combination -hw' + (k : ℤ)*he
    obtain ⟨U,V,hv⟩ := h.follow hu hz
    exact ⟨l,_,_,U,V,ok.1,fun a b => (ok.2 ⟨a,b⟩).elim,hv⟩
  rcases bad with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hs : s = -2 := by omega
  subst s
  exact (forbidden hev hrel v mg h hb hne hz).elim

end
end TruthMines.JacobianDegreeColumn
