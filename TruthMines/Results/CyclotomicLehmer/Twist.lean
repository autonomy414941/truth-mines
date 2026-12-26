module

public import TruthMines.Results.CyclotomicLehmer.Tower

/-!
# Cyclotomic twisting removes collisions

If an automorphism moves level t but fixes a p-power of x,
we can twist x by a root of unity to make it fixed, then remove
at least one level without paying for the field of the twist.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

variable {g : Aut} {t r : ℕ}

private lemma twist_root (hx : Nontorsion x) (h : (g x)^(p.val^r) = x^(p.val^r))
    (hb : Fixes (base p) g) (hn : ¬ Fixes (level p t) g) :
    ∃ ξ ∈ level p (r+t), ξ^(p.val^(r+t)) = 1 ∧ g (ξ*x) = ξ*x := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p.val^(r+t))
  have hz := hζ.ne_zero (pow_pos p.property.pos _).ne'
  let a := g ζ / ζ
  have ha : a^(p.val^(r+t)) = 1 := by
    rw [show a = _ from rfl,div_pow,← map_pow,hζ.pow_eq_one,map_one,div_one]
  have ha' : a^(p.val^r) ≠ 1 := by
    intro he
    have H := hζ.pow (pow_pos p.property.pos _) (pow_add p.val r t)
    apply hn (fixes_level hb H ?_)
    rw [map_pow]
    exact (div_eq_one_iff_eq (pow_ne_zero _ hz)).mp ((div_pow _ _ _).symm.trans he)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow p.property).mp (orderOf_dvd_of_pow_eq_one ha)
  have hl : r < k := by
    by_contra! hle
    apply ha'
    rw [← orderOf_dvd_iff_pow_eq_one,hk]
    exact pow_dvd_pow _ hle
  have hp : IsPrimitiveRoot a (p.val^k) := IsPrimitiveRoot.iff_orderOf.mpr hk
  have hp' := hp.pow (pow_pos p.property.pos _)
    (show p.val^k = p.val^(k-r) * p.val^r by rw [← pow_add,Nat.sub_add_cancel hl.le])
  have he : (x/g x)^(p.val^r) = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hx.1)]
  obtain ⟨i,_,hi⟩ := hp'.eq_pow_of_pow_eq_one he
  let j := p.val^(k-r)*i
  have hξ : (ζ^j)^(p.val^(r+t)) = 1 := by rw [pow_right_comm,hζ.pow_eq_one,one_pow]
  refine ⟨ζ^j,root_mem_level hξ,hξ,?_⟩
  have h1 : g (ζ^j) / ζ^j = x / g x := by
    rw [map_pow,← div_pow]
    exact (pow_mul a _ _).trans hi
  rw [map_mul,mul_comm (ζ^j)]
  exact (div_eq_div_iff (pow_ne_zero _ hz) ((map_ne_zero g).mpr hx.1)).mp h1

private lemma twist_degree {ξ : A} (hξ : ξ ∈ level p (r+t)) :
    degreeOver (level p (r+t)) (ξ*x) ≤ degreeOver (level p t) x := by
  rw [← card_orbit,← card_orbit]
  refine (card_le_card (t := (orbit (level p t) x).image (ξ*·)) ?_).trans card_image_le
  intro y hy
  obtain ⟨σ,hσ,rfl⟩ := get_aut hy
  rw [map_mul,hσ _ hξ]
  exact mem_image_of_mem _ (orbit_of_fixes (fixes_le (level_mono p (by omega)) hσ) x)

theorem twist_down (ht : 2 ≤ t) (hx : Nontorsion x) (h : (g x)^(p.val^r) = x^(p.val^r))
    (hb : Fixes (level p 2) g) (hn : ¬ Fixes (level p (t+1)) g) :
    ∃ b : A, Nontorsion b ∧ height b = height x ∧
      degreeOver (level p t) b ≤ degreeOver (level p (t+1)) x := by
  obtain ⟨ξ,hξ,hξ',he⟩ := twist_root hx h (fixes_le (base_le p 2) hb) hn
  have hu := stable_orbit ht he hb hn (show t ≤ r+(t+1) by omega)
  have hpow : (ξ*x)^(p.val^(r+(t+1))) = x^(p.val^(r+(t+1))) := by
    rw [mul_pow,hξ',one_mul]
  have hp := pow_pos p.property.pos (r+(t+1))
  have hnt := power_nt hx hp
  rw [← hpow] at hnt
  refine ⟨ξ*x,⟨fun h ↦ hnt.1 (by rw [h,zero_pow hp.ne']),fun n hn he ↦ hnt.2 n hn
    (by rw [pow_right_comm,he,one_pow])⟩,?_,?_⟩
  · have H := congrArg height hpow
    rw [height_pow,height_pow] at H
    exact mul_left_cancel₀ (Nat.cast_pos.mpr hp).ne' H
  · have H := card_le_card hu
    rw [card_orbit,card_orbit] at H
    exact H.trans (twist_degree hξ)

end TruthMines.Results.CyclotomicLehmer
