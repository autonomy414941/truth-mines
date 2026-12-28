module

public import TruthMines.Results.JacobianElliptic.Marked

/-!
# Cancelling the common scale in the terminal divisibilities
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {m n a b e u : ℕ} {d j h : ℤ}

theorem ratio_dvd (hc : m.Coprime n) (he : (n:ℤ)*a=(m:ℤ)*b) : m ∣ a :=
  hc.dvd_of_dvd_mul_left ⟨b,by exact_mod_cast he⟩

theorem natural_ratio (hh : 0<h) (hd : 0<d) (hdiv : h ∣ d) :
    ∃ u : ℕ, 0<u ∧ d=h*u := by
  obtain ⟨x,hx⟩ := hdiv
  have hp := pos_of_mul_pos_right (hd.trans_eq hx) hh.le
  exact ⟨x.toNat,by omega,by rw [Int.toNat_of_nonneg hp.le,hx]⟩

theorem cancel_index (hh : 0<h) (hd : d=h*u) (he : h+d*e ∣ (a:ℤ)*d) :
    1+u*e ∣ a := by
  have hv : ((1+u*e:ℕ):ℤ) ∣ (a:ℤ)*u := by
    apply (mul_dvd_mul_iff_left hh.ne').mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    convert he using 1 <;> rw [hd] <;> ring
  have hc : (1+u*e).Coprime u := (Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)
  exact hc.dvd_of_dvd_mul_right (show 1+u*e ∣ a*u by exact_mod_cast hv)

theorem reduced_spread (hh : 0<h) (hj : 0<j) (hd : d=h*u)
    (hc : m.Coprime n) (he : (n:ℤ)*d=(m:ℤ)*j) (hk : h+d*e ∣ j) :
    m ∣ u ∧ 1+u*e ∣ n := by
  constructor
  · have hv : h ∣ j := dvd_trans (dvd_add (dvd_refl h)
      (dvd_mul_of_dvd_left (show h ∣ d from ⟨_,hd⟩) _)) hk
    obtain ⟨v,_,hh'⟩ := natural_ratio hh hj hv
    apply ratio_dvd (b:=v) hc
    apply mul_left_cancel₀ hh.ne'
    rw [hd,hh'] at he
    linear_combination he
  exact cancel_index hh hd (by rw [he];exact dvd_mul_of_dvd_right hk _)

end
end TruthMines.JacobianElliptic
