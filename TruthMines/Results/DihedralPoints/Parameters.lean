module

public import TruthMines.Results.DihedralPoints.Congruence

/-!
# Congruence invariance of the permitted primitive parameters
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

namespace DihedralPoints

variable {f : Form} {k d A z : ℕ} {F v w : O f} {x y : ℤ}

def Parameter (k : ℕ) (F v : O f) : Prop :=
  ∃ (x y : ℤ) (z : ℕ), Point f k x y z ∧ Lift k F v (pack f x y)

lemma reconstruct (hk : 0 < k) (hF : Admissible k F A)
    (hl : Lift k F v (pack f x y)) (hz : A * N f v = denom f F ^ 2 * z)
    (hc : Nat.Coprime (f.a * x.natAbs ^ 2) (f.b * y.natAbs ^ 2)) :
    Point f k x y z := by
  have he : f.a * x.natAbs ^ 2 + f.b * y.natAbs ^ 2 = f.c * z^k := by
    have e := congrArg (N f) hl
    rw [N_mul,N_mul,N_pow,N_pow,N_nat,hF.norm,pack_norm] at e
    apply Nat.eq_of_mul_eq_mul_left f.ha
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos (denom_pos _ hF.ne_zero) 2) k)
    rw [← e,mul_assoc (f.a*f.c),← mul_pow,hz,mul_pow]
    ring
  have hp : 0 < z := by
    by_contra! h
    have hz0 := Nat.eq_zero_of_le_zero h
    subst z
    rw [zero_pow hk.ne',mul_zero] at he
    obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp he
    simp [hl,hr] at hc
  exact ⟨hp,he,hc⟩

lemma Parameter.shift (hk : 0 < k) (hF : Admissible k F A)
    (hp : Parameter k F ((d : O f) * v))
    (hd : d ∣ denom f F) (hw : Primitive w)
    (he : (modulus k F : O f) ∣ w - v) :
    Parameter k F ((d : O f) * w) := by
  obtain ⟨x,y,z,h,hl⟩ := hp
  have hm : (modulus k F : O f) ∣ d*w - d*v := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right he _
  obtain ⟨s,t,ht⟩ := shift_lift hl hm
  have hn : (↑(denom f F ^ 2 : ℕ) : O f) ∣ d*w - d*v := by
    apply dvd_trans _ hm
    rw [modulus,Nat.cast_pow,Nat.cast_pow]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨z',hz'⟩ := shift_norm hn (dvd_of_mul_right_eq z (hl.norm hk hF h).symm)
  exact ⟨_,_,_,reconstruct hk hF ht hz' (shift_primitive hw hd h s t ht),ht⟩

end DihedralPoints
