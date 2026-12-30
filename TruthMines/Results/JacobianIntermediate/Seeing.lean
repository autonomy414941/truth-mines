module

public import TruthMines.Results.JacobianIntermediate.Lift
public import TruthMines.Results.JacobianIntermediate.Progress
public import TruthMines.Results.JacobianConsecutive.Stop

/-!
# Seeing a factor of the fiber at a pole of the other component
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

/-- P here is the chosen fiber equation, with its constant already
subtracted. E must contribute positive transverse degree on this face. -/
def Seen (M : ℤ) (P Q E : LaurentPolyY K) : Prop :=
  ∃ f : LaurentPolyY K →+* LaurentPolyY K, Function.Injective f ∧ (∀ c, f (C c)=C c) ∧
    (∀ {U V}, Pair 2 3 U V → Pair 2 3 (f U) (f V)) ∧
    ∃ (N a r s j i : ℤ), 0<a ∧ Lift f M N a ∧ s≤r*N ∧ 0<r ∧ Sharp r s 0 (f P) ∧ 0<(face r s 0 (f P)).natDegree ∧
      0<j ∧ Sharp r s j (f Q) ∧ Sharp r s i (f E) ∧ 0<(face r s i (f E)).natDegree

theorem seen_turn (t : Turn r s u v z) (hr : 0<r)
    (hl : Lift t.f M N r)
    (h : Seen N (t.f P) (t.f Q) (t.f E)) : Seen M P Q E := by
  obtain ⟨f,hf,hc,hj,m,a,x,y,j,i,ha,hL,h⟩ := h
  exact ⟨f.comp t.f,hf.comp (turn_injective t hr),fun c => by
    rw [RingHom.comp_apply,t.constants,hc],fun h' => hj (t.pair h'),m,a*r,x,y,j,i,
      mul_pos ha hr,hl.chain hL,h⟩

theorem sharp_unique (h : Sharp r s a P) (g : Sharp r s d P) : a=d :=
  le_antisymm (le_of_not_gt fun hw => h.top (g.lim.face_zero hw))
    (le_of_not_gt fun hw => g.top (h.lim.face_zero hw))

/-- A high term of a multiple of G cannot be short if G
accounts for the entire transverse degree of the fiber. -/
theorem short_multiple (hr : 0<r) (hg : Sharp r s j G)
    (hn : (face r s j G).natDegree=k) (hd : G ∣ R)
    (hl : Short r s (2*d) k R) : Bound r s d R := by
  obtain ⟨S,rfl⟩ := hd
  by_cases hs : S=0
  · rw [hs,mul_zero];exact bound_zero _ _ _
  have hw := sharp_exact hr.ne' s hs
  have hp := hg.mul hw
  apply hp.lim.weaken
  by_contra! hh
  have he := hl (by omega) hp.lim hp.top
  rw [hg.lim.face_mul hw.lim,Polynomial.natDegree_mul hg.top hw.top,hn] at he
  omega

theorem at_zero (hr : 0<r) (hp : Sharp r s 0 P)
    (hn : (face r s 0 P).natDegree=k) (hk : 0<k)
    (he : P=E*G) (hg : Bound r s d G) (hs : s≤r*M) (hh : ¬ Seen M P Q E)
    (hx : G*Q^n = P*T+R) (hl : Short r s (2*d) k R) : Bound r s d R := by
  rcases le_or_gt (vWeight r s Q) 0 with hq|hq
  · have hw : Bound r s d (G*Q^n) := by
      simpa only [mul_zero,add_zero] using hg.mul (((exact_limit _ _ _).weaken hq).pow n)
    have hj : P*T=G*Q^n-R := by rw [hx,add_sub_cancel_right]
    intro p h
    by_contra! ht
    let x := vWeight r s R
    have hv : d<x := ht.trans_le (weight_le_vWeight h)
    have hf := sharp_exact hr.ne' s (show R≠0 by intro e;simp [e] at h)
    have hb : Bound r s x T := by
      apply limit_mul_cancel hp.lim hp.top hr.ne'
      rw [zero_add,hj]
      exact (hw.weaken hv.le).sub hf.lim
    have hm := hp.lim.face_mul hb
    rw [zero_add,hj,face_sub,hw.face_zero hv,zero_sub] at hm
    have h₁ := Polynomial.natDegree_le_of_dvd (show face r s 0 P ∣ -face r s x R from
      ⟨_,hm⟩) (neg_ne_zero.mpr hf.top)
    rw [Polynomial.natDegree_neg,hn] at h₁
    exact (hl (by change 2*d < 2*x;omega) hf.lim hf.top).not_ge (Int.ofNat_le.mpr h₁)
  have hq' : Q≠0 := by
    intro h
    rw [h] at hq
    simp [vWeight] at hq
  have hem : E*G≠0 := he ▸ hp.ne
  have e := sharp_exact hr.ne' s (left_ne_zero_of_mul hem)
  have g := sharp_exact hr.ne' s (right_ne_zero_of_mul hem)
  have hz : (face r s (vWeight r s E) E).natDegree=0 := by
    by_contra! h
    exact hh ⟨RingHom.id _,Function.injective_id,fun _ => rfl,fun h => h,
      M,1,_,_,_,_,by decide,(by intro H w h';rw [one_mul];exact h'),hs,hr,hp,hn ▸ hk,
      hq,sharp_exact hr.ne' s hq',e,Nat.pos_of_ne_zero h⟩
  have hs : 0=vWeight r s E+vWeight r s G :=
    sharp_unique hp (he.symm ▸ e.mul g)
  rw [hs,he,e.lim.face_mul g.lim,Polynomial.natDegree_mul e.top g.top,hz,zero_add] at hn
  apply short_multiple hr g hn _ hl
  have h₁ : R=G*Q^n-P*T := by rw [hx,add_comm,add_sub_cancel_right]
  rw [h₁,he]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

end
end TruthMines.JacobianIntermediate
