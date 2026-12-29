module

public import TruthMines.Results.JacobianIntermediate.Lower

/-!
# Keeping track of the polynomial removed from a Keller mate
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

/-- Lower Q until its degree is no longer divisible by the degree of P.
The shear is part of the conclusion, since it changes the degree pair. -/
theorem reduced_mate [CharZero K] {Q : MvPolynomial (Fin 2) K} (h : IsPlanarKellerPair P Q) (hp : 1<P.totalDegree) :
    ∃ B : Polynomial K, (¬P.totalDegree ∣ Q.totalDegree → B=0) ∧
      (Q-Polynomial.aeval P B).totalDegree≤Q.totalDegree ∧
      ¬P.totalDegree ∣ (Q-Polynomial.aeval P B).totalDegree := by
  by_cases hd : P.totalDegree ∣ Q.totalDegree
  · have := (degrees_positive h).2
    obtain ⟨A,ha⟩ := lower h hd (by omega)
    obtain ⟨B,_,hb,hn⟩ := reduced_mate (subtract_base h A) hp
    refine ⟨A+B,fun h' => (h' hd).elim,?_⟩
    rw [map_add,← sub_sub]
    exact ⟨hb.trans ha.le,hn⟩
  exact ⟨0,fun _ => rfl,by rw [map_zero,sub_zero];exact ⟨le_rfl,hd⟩⟩
termination_by Q.totalDegree

theorem coprime_degrees [CharZero K] (h : IsPlanarKellerPair P Q)
    (hd : ¬P.totalDegree ∣ Q.totalDegree) :
    ∃ g m n : ℕ, 0<g ∧ P.totalDegree=g*m ∧ Q.totalDegree=g*n ∧
      m.Coprime n ∧ 2≤m ∧ 0<n := by
  obtain ⟨hp,hq⟩ := degrees_positive h
  let g := P.totalDegree.gcd Q.totalDegree
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hp
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left P.totalDegree Q.totalDegree)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right P.totalDegree Q.totalDegree)
  let m := P.totalDegree/g
  let n := Q.totalDegree/g
  change g*m=P.totalDegree at h₁
  change g*n=Q.totalDegree at h₂
  refine ⟨g,m,n,hg,h₁.symm,h₂.symm,Nat.coprime_div_gcd_div_gcd hg,?_,?_⟩
  · by_contra! hm
    have hn : 0≤m := Nat.zero_le _
    rcases show m=0 ∨ m=1 by omega with he|he
    · rw [he,mul_zero] at h₁;omega
    rw [he,mul_one] at h₁
    exact hd ⟨n,by rw [← h₁,h₂]⟩
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h₂
  omega

end
end TruthMines.JacobianElliptic
