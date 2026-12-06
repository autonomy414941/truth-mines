import TruthMines.RadoBoundedness.FourColours.PadicClass

/-!
# Six dyadic colours for x + 14y = 2z

Record the valuation modulo three and the odd part modulo four. Each of
the six colours occurs on every six-term progression of ratio seven halves.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.FourteenLower

private def code (v u : ℕ) : Fin 6 := ⟨2*(v%3)+(u%4)/2, by omega⟩

/-- The two possible odd residues supply one bit at each of three valuation residues. -/
def dyadicSix (n : ℕ) : Fin 6 := code (n.factorization 2) (n / 2^(n.factorization 2))

private theorem chart {n : ℕ} (hn : 0<n) :
    ∃ v u : ℕ, n=2^v*u ∧ ¬2∣u ∧ dyadicSix n=code v u :=
  ⟨_,_,(Nat.ordProj_mul_ordCompl_eq_self n 2).symm,Nat.not_dvd_ordCompl (by decide) hn.ne',rfl⟩

private theorem same {v w u t : ℕ} (hu : ¬2∣u) (ht : ¬2∣t) (h : code v u=code w t) :
    v%3=w%3 ∧ u%4=t%4 := by
  have E := congrArg Fin.val h
  change 2*(v%3)+(u%4)/2=2*(w%3)+(t%4)/2 at E
  omega

/-- The six-colouring excludes every positive monochromatic solution. -/
theorem dyadicSix_avoids {x y z : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (E : x+14*y=2*z) (H : dyadicSix x=dyadicSix y) (J : dyadicSix y=dyadicSix z) : False := by
  obtain ⟨i,u,X,hu,Cx⟩ := chart hx
  obtain ⟨j,v,Y,hv,Cy⟩ := chart hy
  obtain ⟨k,w,Z,hw,Cz⟩ := chart hz
  obtain ⟨IJ,_⟩ := same hu hv (Cx.symm.trans (H.trans Cy))
  obtain ⟨JK,VW⟩ := same hv hw (Cy.symm.trans (J.trans Cz))
  have eqn : 2^i*u+2^(j+1)*(7*v)=2^(k+1)*w := by
    rw [X,Y,Z] at E
    linear_combination E
  have odd : ¬2∣7*v := by omega
  rcases padic_three_cases (by decide : Nat.Prime 2) hu odd hw eqn with
    ⟨d,_,A,_⟩ | ⟨d,_,A,_⟩ | ⟨d,A,B,C⟩
  · omega
  · omega
  · have D : 2≤d := by omega
    obtain ⟨s,rfl⟩ : ∃ s, d=s+2 := ⟨d-2,by omega⟩
    have eq4 : 4*(2^s*u)+7*v=w := by linear_combination C
    omega

private theorem code_of_odd {u : ℕ} (v : ℕ) (hu : ¬2∣u) :
    dyadicSix (2^v*u)=code v u := by
  have U : u≠0 := fun h => hu (h ▸ dvd_zero 2)
  have val : (2^v*u).factorization 2=v := by
    rw [Nat.factorization_mul (by positivity) U, Finsupp.add_apply,
      Nat.factorization_pow_self (by decide), Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
  unfold dyadicSix
  rw [val,Nat.mul_div_cancel_left _ (by positivity : 0<2^v)]

/-- Each of the six colours appears on every six-term dilate of the progression of ratio 7/2. -/
theorem dyadicSix_hits {n : ℕ} (hn : 0<n) (c : Fin 6) :
    ∃ i : Fin 6, dyadicSix (2^(5-i.val)*7^i.val*n)=c := by
  obtain ⟨v,u,X,hu,_⟩ := chart hn
  have all : ∀ (r : Fin 3) (s : Fin 4) (k : Fin 6), s.val%2=1 →
      ∃ i : Fin 6, code (5-i.val+r.val) (7^i.val*s.val)=k := by decide +kernel
  obtain ⟨i,hi⟩ := all ⟨v%3,by omega⟩ ⟨u%4,by omega⟩ c (by dsimp; omega)
  refine ⟨i,?_⟩
  have odd : ¬2∣7^i.val*u := by
    intro bad
    rcases Nat.prime_two.dvd_mul.mp bad with H|H
    · exact (by decide : ¬2∣7) (Nat.prime_two.dvd_of_dvd_pow H)
    · exact hu H
  rw [X,show 2^(5-i.val)*7^i.val*(2^v*u)=2^(5-i.val+v)*(7^i.val*u) by ring,
    code_of_odd _ odd]
  apply Eq.trans _ hi
  apply Fin.ext
  dsimp [code]
  rw [Nat.add_mod_mod, Nat.mul_mod_mod]

end FourteenLower

/-- Together with the four-colour obstruction this leaves exactly 5 and 6 as the possible values. -/
theorem minColours_one_fourteen_neg_two_le_six : minColours ![1,14,-2] ≤ 6 := by
  apply minColours_le_of_avoids
  apply (avoidsColoring_iff_avoidsThree 1 14 (-2) 6).mpr
  refine ⟨FourteenLower.dyadicSix, fun x y z hx hy hz H J E => ?_⟩
  exact FourteenLower.dyadicSix_avoids hx hy hz (by omega) H J

end TruthMines.RadoBoundedness
