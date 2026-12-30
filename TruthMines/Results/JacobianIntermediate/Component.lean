module

public import TruthMines.Results.JacobianIntermediate.Descent
public import TruthMines.Results.JacobianConsecutive.Division

/-!
# A detecting face for each nonunit factor of a fiber
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

variable [CharZero K] [IsAlgClosed K]

theorem start_bound (hm : 0<m) (hp : PureTop m P)
    (he : P=E*G) (hg : Bound 1 1 (1*a) G) (hh : ¬ Seen 1 P Q E)
    (hx : G*Q^n=P*T+R) (hl : Bound 0 1 ((m:ℤ)-1) R) :
    Bound 1 1 ((m:ℤ)+1*a) R := by
  have hp' : Sharp 1 1 m P := ⟨hp.total,hp.tip.face_ne (by decide) (by simp)⟩
  by_contra bad
  obtain ⟨z,b,j,t,hlift,_,hb,hj,hbot,hwi,hnot⟩ :=
    follow_remainder (by decide) hp' hp.face (short_at_start hl) bad
  apply hnot
  have hres := on_vertex (M:=1+1*1-1) (a:=a) (G:=t.f G) (E:=t.f E) (Q:=t.f Q) (n:=n) (T:=t.f T)
    (i:=j) (v:=1+1-1) t.hu hb (by rw [hj];exact_mod_cast hm) hbot
    (by rw [he,map_mul]) (t.push hg)
    (by decide) (fun hyp => hh (seen_turn t (by decide) (hlift 1 (by decide)) hyp))
    (by simpa only [map_mul,map_pow,map_add] using congrArg t.f hx)
    (by rw [hj];exact hwi : Witness 1 (1+1-1) (2*(1*j+(1+1-1)*b+1*a)) b (t.f R))
  rw [hj] at hres
  exact hres

/-- This applies to the specified factor E even for a reducible fiber.
Dividing the cofactor times Qⁱ makes it possible to track a single component
through all the choices of roots in the descent. -/
theorem component_seen (hm : 0<m) (hp : PureTop m P) (hq : Regular Q)
    (he : P=E*G) (hg : Regular G) (hu : ¬ IsUnit E) (hj : Pair 2 3 P Q) :
    Seen 1 P Q E := by
  by_contra hh
  let d := (vWeight 1 1 G).toNat
  have hb : Bound 1 1 (1*(d:ℤ)) G := (exact_limit _ _ _).weaken (by rw [one_mul];omega)
  have hR (i : ℕ) : ∃ R, E*G ∣ G*Q^i-R ∧ Regular R ∧ Bound 1 1 (↑(m+d:ℕ)) R := by
    have hq' : Regular (Q^i) := (hq.pow i).weaken (by rw [mul_zero])
    obtain ⟨T,R,hx,_,hr,hl⟩ := hp.divide (regular_mul hg hq')
    refine ⟨R,⟨T,by rw [hx,add_sub_cancel_right,he]⟩,hr,?_⟩
    rw [Nat.cast_add]
    simpa only [one_mul] using start_bound hm hp he hb hh hx hl
  have hn : E*G ≠ 0 := he ▸ (show Sharp 1 1 m P from
    ⟨hp.total,hp.tip.face_ne (by decide) (by simp)⟩).ne
  obtain ⟨a,ha,h⟩ := cofactor_relation (right_ne_zero_of_mul hn) hR
  obtain ⟨c,hc,hj⟩ := hj.unit
  rw [he] at hj
  exact component_free hj hc hu ha h

end
end TruthMines.JacobianIntermediate
