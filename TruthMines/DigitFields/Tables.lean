module

public import TruthMines.DigitFields.Parameters

/-!
# Combining finite rational tables

Control each entry separately while taking disjoint unions and Cartesian
products. Pass to the sum of the heights only at the separation step.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {A B : Type} {s : A → ℕ → ℚ} {t : B → ℕ → ℚ} {H K : ℝ}

def Stock (s : A → ℕ → ℚ) (H : ℝ) :=
  ∀ i, ∀ᶠ n in along, height (s i n) ≤ H * n

def pairs (s : A → ℕ → ℚ) (t : B → ℕ → ℚ) (i : A × B) := s i.1 * t i.2

theorem Stock.sum (hs : Stock s H) (ht : Stock t K) (hH : 0 < H) (hK : 0 < K) :
    Stock (Sum.elim s t) (H+K) := by
  rintro (i|i)
  · filter_upwards [hs i] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) (Nat.cast_nonneg _))
  · filter_upwards [ht i] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH.le) (Nat.cast_nonneg _))

theorem Stock.prod (hs : Stock s H) (ht : Stock t K) : Stock (pairs s t) (H+K) := by
  rintro ⟨i,j⟩
  filter_upwards [hs i,ht j] with n hn hm
  rw [add_mul]
  exact (height_mul_le ..).trans (add_le_add hn hm)

theorem Stock.moderate (hs : Stock s H) (hH : 0 < H) (i : A) : Moderate (s i) :=
  ⟨H,hH,hs i⟩

theorem Stock.budget [Fintype A] (hs : Stock s H) (hH : 0 < H) :
    LowComplexityNumbers.Budget s ((Fintype.card A + 1 : ℝ) * H) := by
  filter_upwards [eventually_all.mpr hs] with n hn
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hn i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_one_mul,add_mul,mul_assoc]
  exact le_add_of_nonneg_right (by positivity)

variable [Fintype A] [Fintype B] {w : Place ℚ} {P Q R : ℝ → ℝ → Prop} {x y : Limit}

theorem left_table (h : Printed s w P x) (t : B → ℕ → ℚ) :
    Printed (Sum.elim s t) w P x := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨Sum.elim c 0,?_,?_⟩
  · rintro (i|j)
    · exact hc i
    · exact InBand.zero
  · simp [Fintype.sum_sum_type]

theorem right_table (s : A → ℕ → ℚ) (h : Printed t w P y) :
    Printed (Sum.elim s t) w P y := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨Sum.elim 0 c,?_,?_⟩
  · rintro (i|j)
    · exact InBand.zero
    · exact hc j
  · simp [Fintype.sum_sum_type]

theorem product_table (hs : ∀ i, Moderate (s i)) (ht : ∀ j, Moderate (t j))
    (hx : Printed s w P x) (hy : Printed t w Q y)
    (h : ∀ a b c d, P a b → Q c d → R (a+c) (b+d)) :
    Printed (pairs s t) w R (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨fun i => u i.1 * v i.2,fun i => (hu i.1).mul (hv i.2) h,?_⟩
  erw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change value (s i * t j) * (u i * v j) = value (s i) * u i * (value (t j) * v j)
  rw [value_mul (hs _) (ht _),mul_mul_mul_comm]

theorem product_precision (x y : Limit) (r : ℝ) :
    ∃ c d : ℝ, ∀ u v, Small c (x-u) → Small d (y-v) → Small r (x*y-u*v) := by
  obtain ⟨a,ha⟩ := bounded x
  obtain ⟨b,hb⟩ := bounded y
  refine ⟨min a (r-b),r-a,fun u v hu hv => ?_⟩
  have ht : Small a u := by simpa using ha.sub (hu.mono (min_le_left ..))
  rw [show x*y-u*v = u*(y-v)+(x-u)*y by ring]
  exact ((ht.mul hv).mono (by linarith)).add
    (((hu.mono (min_le_right ..)).mul hb).mono (by linarith))

end TruthMines.DigitFields
