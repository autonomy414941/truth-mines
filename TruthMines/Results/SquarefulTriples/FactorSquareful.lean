module

public import TruthMines.Results.SquarefulTriples.PrimitiveEstimate

/-!
# Squarefulness of the factors of a difference of two squares
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {m n u v z : ℕ}

lemma split_squareful (hc : m.Coprime n) :
    Squareful (m*n) ↔ Squareful m ∧ Squareful n := by
  constructor
  · intro h
    constructor
    · intro p hp hd
      exact ((Nat.Coprime.of_dvd_left hd hc).pow_left 2).dvd_of_dvd_mul_right
        (h p hp (dvd_mul_of_dvd_left hd _))
    · intro p hp hd
      exact ((Nat.Coprime.of_dvd_left hd hc.symm).pow_left 2).dvd_of_dvd_mul_left
        (h p hp (dvd_mul_of_dvd_right hd _))
  · rintro ⟨hl,hr⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hl p hp h) _)
      (fun h => dvd_mul_of_dvd_right (hr p hp h) _)

lemma both_even_squareful (hm : 2 ∣ m) (hn : ¬2 ∣ n) (hc : m.Coprime n) :
    Squareful (2*m*(2*n)) ↔ Squareful (2*m) ∧ Squareful n := by
  have hd : 2^2 ∣ 2*m*n := dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul_left _ hm) _
  have h : (2*m).Coprime n :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_two.coprime_iff_not_dvd.mpr hn,hc⟩
  rw [← split_squareful h]
  rw [show 2*m*(2*n) = 2^1*(2*m*n) by ring]
  constructor
  · exact fun h => strip_power Nat.prime_two h (fun _ => hd)
  · intro h p hp hp'
    rcases hp.dvd_mul.mp hp' with h'|h'
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h')
      rw [he]; exact dvd_mul_of_dvd_right hd _
    · exact dvd_mul_of_dvd_right (h p hp h') _

lemma odd_coprime (he : u+v = 2*z) (ho : ¬2 ∣ u) : u.Coprime z ↔ u.Coprime v := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
  rw [← Nat.coprime_add_self_right (m:=u) (n:=v),add_comm v,he,Nat.coprime_mul_iff_right,
    and_iff_right hc]

lemma even_coprime (he : m+n = z) :
    (2*m).Coprime z ↔ ¬ 2 ∣ z ∧ m.Coprime n := by
  subst z
  rw [Nat.coprime_mul_iff_left,Nat.prime_two.coprime_iff_not_dvd]
  rw [add_comm m n,Nat.coprime_add_self_right]

lemma flip_coprime (he : u+v = 2*z) : u.Coprime z ↔ v.Coprime z := by
  have hi : ∀ a b : ℕ, a+b = 2*z → a.Coprime z → b.Coprime z := by
    intro a b hab hc
    by_contra hn
    obtain ⟨p,hp,hb,hz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hu := dvd_mul_of_dvd_right hz 2
    rw [← hab] at hu
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(Nat.dvd_add_iff_left hb).mpr hu,hz⟩ hc
  exact ⟨hi _ _ he,hi _ _ ((add_comm _ _).trans he)⟩

end SquarefulTriples.Hyperbola
