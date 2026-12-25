module

public import TruthMines.Results.ModularSwitch.Cyclic
public import TruthMines.Results.ModularSwitch.Boxes

/-!
# A linear functional killing every frequency outside a prescribed box
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {K : Type} [Field K] {m N q : ℕ} [NeZero m] {ζ η : K}

def functional (ζ : K) (v : Freq N m) (f : Point N → K) : K :=
  ∑ x, (∏ i ∈ x, -charVal ζ (-v i)) * f x

omit [NeZero m] in
theorem functional_prod (ζ : K) (v : Freq N m) (a : Fin N → K) :
    functional ζ v (fun x => ∏ i ∈ x, a i) =
      ∏ i, (1 - charVal ζ (-v i) * a i) := by
  simp only [functional, ← prod_mul_distrib, neg_mul, sub_eq_add_neg, prod_one_add,
    powerset_univ]

theorem functional_wave (h : IsPrimitiveRoot ζ m) (u v : Freq N m) {i : Fin N}
    (he : v i = u i) : functional ζ v (wave ζ u) = 0 := by
  have hw : wave ζ u = fun x => ∏ j ∈ x, charVal ζ (u j) := funext fun x =>
    char_sum h x u
  rw [hw, functional_prod]
  apply prod_eq_zero (mem_univ i)
  rw [he, ← char_add h, neg_add_cancel, char_zero, sub_self]

theorem distinct_roots (h : IsPrimitiveRoot ζ m) (hmq : Nat.Coprime m q)
    (hη : η^q = 1) (h1 : η ≠ 1) (v : ZMod m) :
    1 - charVal ζ (-v) * η ≠ 0 := by
  intro e
  have he : η = charVal ζ v := by
    have hz := sub_eq_zero.mp e
    calc
      η = charVal ζ v * (charVal ζ (-v) * η) := by
        rw [← mul_assoc, ← char_add h, add_neg_cancel, char_zero, one_mul]
      _ = charVal ζ v := by rw [← hz, mul_one]
  have hm : η^m = 1 := he.symm ▸ char_period h v
  apply h1
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  rw [← hmq.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hη)

omit [NeZero m] in
theorem functional_zero {v : Freq N m} {S : Finset (Freq N m)} {f : Point N → K}
    (hf : InList (wave ζ) S f) (hz : ∀ u ∈ S, functional ζ v (wave ζ u) = 0) :
    functional ζ v f = 0 := by
  induction hf with
  | empty => simp [functional]
  | gen u hu => exact hz u hu
  | @add f g _ _ ih ig =>
    unfold functional at *
    simp only [mul_add, sum_add_distrib, ih, ig, add_zero]
  | @scale c f _ ih =>
    unfold functional at *
    simp only [mul_left_comm _ c, ← mul_sum, ih, mul_zero]

theorem frequency_lower (h : IsPrimitiveRoot ζ m) (hmq : Nat.Coprime m q)
    (hη : η^q = 1) (h1 : η ≠ 1) {S : Finset (Freq N m)}
    (hs : InList (wave ζ) S (fun x : Point N => η^x.card)) :
    m^N ≤ S.card * (m-1)^N := by
  apply cover_bound
  intro v
  by_contra! hn
  have hz := functional_zero (v := v) hs (fun u hu => by
    obtain ⟨i, hi⟩ := hn u hu
    exact functional_wave h u v hi)
  have he : (fun x : Point N => η^x.card) = fun x => ∏ _i ∈ x, η := by
    simp only [prod_const]
  rw [he, functional_prod] at hz
  exact (prod_ne_zero_iff.mpr fun i _ => distinct_roots h hmq hη h1 (v i)) hz


end TruthMines.Results.ModularSwitch
