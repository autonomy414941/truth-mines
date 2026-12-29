module

public import TruthMines.Results.JacobianElliptic.Arithmetic
public import TruthMines.Results.JacobianElliptic.Size

/-!
# The contact inequality leaves only two possible reduced first degrees
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {m n a e u : ℕ} {d j h : ℤ}

theorem small_first (hm : 2≤m) (ha : 2≤a) (hu : 0<u) (hd : m ∣ u) (hv : m ∣ a)
    (hk : 1+u*e ∣ a-1)
    (hs : ((u:ℤ)-2)*((a:ℤ)-1)≤2*(1+(u:ℤ)*e)) : m=2 ∨ m=3 := by
  have h₀ := Nat.le_of_dvd (show 0<a-1 by omega) hk
  have h₁ : 1+(u:ℤ)*e≤(a:ℤ)-1 := by
    have he : ((1+u*e:ℕ):ℤ)≤((a-1:ℕ):ℤ) := Int.ofNat_le.mpr h₀
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_one] at he
    exact he
  have h₂ : (u:ℤ)≤4 := by
    apply le_of_mul_le_mul_right _ (show 0<(a:ℤ)-1 by omega)
    linarith only [hs,h₁]
  have h₃ := Nat.le_of_dvd hu hd
  by_contra! hn
  have hm' : m=4 := by omega
  have hu' : u=4 := by omega
  rw [hm'] at hv
  rw [hu',show ((4:ℕ):ℤ)=4 by decide] at hs h₁
  omega

theorem restriction (hm : 2≤m) (ha : 0<a) (he : 0<e) (hv : m ∣ a)
    (hc : m.Coprime n) (hr : (n:ℤ)*d=(m:ℤ)*j)
    (hd : 0<d) (hj : 0<j) (hh : 0<h) (hg : h ∣ d)
    (h₁ : h+d*e ∣ j) (h₂ : h+d*e ∣ ((a:ℤ)-1)*d)
    (hs : (d-2*h)*((a:ℤ)-1)≤2*(h+d*e)) :
    (m=2 ∨ m=3) ∧ ∃ k : ℕ, 0<k ∧ 1+k*m ∣ n := by
  obtain ⟨u,hu,hu'⟩ := natural_ratio hh hd hg
  obtain ⟨h₃,h₄⟩ := reduced_spread hh hj hu' hc hr h₁
  have ha' := hm.trans (Nat.le_of_dvd ha hv)
  have h₅ : 1+u*e ∣ a-1 := cancel_index hh hu' (by
    rw [Nat.cast_sub ha,Nat.cast_one];exact h₂)
  have h₆ : ((u:ℤ)-2)*((a:ℤ)-1)≤2*(1+(u:ℤ)*e) := by
    apply le_of_mul_le_mul_left _ hh
    rw [hu'] at hs
    linarith only [hs]
  refine ⟨small_first hm ha' hu h₃ hv h₅ h₆,?_⟩
  obtain ⟨r,hr⟩ := h₃
  have hr' : 0<r := Nat.pos_of_ne_zero (fun h => hu.ne' (by rw [hr,h,mul_zero]))
  exact ⟨r*e,mul_pos hr' he,by rw [show r*e*m=u*e by rw [hr];ring];exact h₄⟩

end
end TruthMines.JacobianElliptic
