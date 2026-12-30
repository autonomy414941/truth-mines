module

public import TruthMines.Results.JacobianIntermediate.Cutoff
public import TruthMines.Results.JacobianConsecutive.Follow

/-!
# Root choices and the terminating measure
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem unit_power (r s d : ℤ) (P : LaurentPolyY K) :
    Power r s d 1 P (face r s d P) := ⟨1,one_ne_zero,by simp⟩

theorem turn_injective (t : Turn r s u v z) (hr : 0<r) : Function.Injective t.f := by
  apply (injective_iff_map_eq_zero t.f).mpr
  intro X hx
  by_contra hn
  have hl := t.leading (exact_limit r s X)
  have hf := exact_face hr.ne' s hn
  rw [hx,(bound_zero u v (vWeight r s X-1)).face_zero (by omega)] at hl
  exact hf (Polynomial.comp_X_add_C_eq_zero_iff.mp hl.symm)

theorem turn_bottom (t : Turn r s u v z) (hp : Sharp r s d P)
    (hz : (face r s d P).rootMultiplicity z=k) :
    ∃ i, u*i+v*k=d ∧ Bottom u v i k (t.f P) := by
  have ht := t.leading hp.lim
  have hn : face u v d (t.f P)≠0 := by
    rw [ht,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff];exact hp.top
  obtain ⟨i,_,hi⟩ := first_point hn (show _ = k by
    rw [ht,← Polynomial.rootMultiplicity_eq_natTrailingDegree,hz])
  refine ⟨i,hi,?_⟩
  simpa only [Nat.cast_one,one_mul] using
    t.bottom (by simpa only [Nat.cast_one,one_mul] using hp.lim :
      Bound r s (↑(1:ℕ)*d) P) (unit_power r s d P) hp.top hz hi

/-- If the height stays fixed, the root is nonzero and the new
primitive horizontal weight must be one. This drops the integer weight. -/
theorem Step.progress [CharZero K] (w : Step u v i k P r s)
    (hu : 0<u) (hk : 0<k) (h : Bottom u v i k P)
    (hd : 0<r*i+s*k) (hz : (face r s (r*i+s*k) P).rootMultiplicity z=b) :
    Prod.Lex (· < ·) (· < ·) (b,(r*i+s*k).toNat) (k,(u*i+v*k).toNat) := by
  have hn := h.tip.face_ne w.pos.ne' (show r*i+s*k=r*i+s*k by rfl)
  have hb := mult_le hn z
  rw [w.degree h,hz] at hb
  rcases hb.eq_or_lt with he|he
  · rw [he] at hz ⊢
    have hnz : z≠0 := by
      rintro rfl
      have low : Below r s (↑(1:ℕ)*(r*i+s*k)) (1*k) P := by
        simpa only [Nat.cast_one,one_mul] using w.split hd
      exact (low.low w.pos (unit_power _ _ _ _) hn).ne hz
    have hx := face_cost w.pos w.prim (unit_power _ _ _ _) (by decide) hn hnz
    rw [w.degree h,hz] at hx
    have hr : r≤1 := le_of_mul_le_mul_right (by rw [one_mul];exact hx)
      (show (0:ℤ)<k by exact_mod_cast hk)
    have he : r=1 := by have := w.pos;omega
    have ht : u*(r*i+s*k)<r*(u*i+v*k) := by
      linarith only [mul_lt_mul_of_pos_right w.slope (show (0:ℤ)<k by exact_mod_cast hk)]
    rw [he,one_mul,one_mul] at ht
    rw [he,one_mul] at hd ⊢
    have hh := mul_le_mul_of_nonneg_right (show 1≤u by omega) hd.le
    exact .right _ (by omega)
  exact .left _ _ he

end
end TruthMines.JacobianIntermediate
