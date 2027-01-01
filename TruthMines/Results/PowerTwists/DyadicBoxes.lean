module

public import TruthMines.Results.PowerTwists.Dimensions
public import TruthMines.Results.PowerTwists.HeightRange
public import TruthMines.Results.PowerTwists.ScaleSum

/-!
# Covering primitive points by dyadic boxes

Record a scale for each slot, plus the excess of the height over the
product of the lower endpoints raised to their slot exponents. The
number of possible denominators and the cost of the box then use
exactly the two grades in the scale sum.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

abbrev Scale (m : ℕ) := Option (Fin m) → ℕ

variable {m : ℕ}

def boxHeight (u : Scale m) := (2:ℝ)^heightIndex u

def boxExtra (r : ℕ) (u : Scale m) := (2:ℝ)^grade (padding r) (u ∘ some)

def choices (u : Scale m) := Fintype.piFinset (fun i : Fin m => range (2^(u (some i)+1)))

def volume (u : Scale m) := ∏ i : Fin m, (2:ℝ)^(u (some i)+1)

def allowance (r T : ℕ) (u : Scale m) :=
  min 1 ((2:ℝ)^T/(boxHeight u ^ r * boxExtra r u))

lemma choices_card (u : Scale m) : (#(choices u):ℝ) = volume u := by
  simp only [choices,Fintype.card_piFinset,card_range,Nat.cast_prod,Nat.cast_pow,
    Nat.cast_ofNat,volume]

lemma product_le_volume {u : Scale m} {s : Fin m → ℕ} (h : s ∈ choices u) :
    (∏ i, (s i:ℝ)) ≤ volume u := by
  unfold volume
  apply prod_le_prod₀ (by intros; positivity)
  intro i _
  exact_mod_cast (mem_range.mp (Fintype.mem_piFinset.mp h i)).le

lemma bound_as_scale (u : Scale m) (r T : ℕ) {β : ℝ} (hb : 0 < β) :
    volume u * boxHeight u * allowance r T u ^ β =
      2^m * scaleTerm (cost r) gain β T u := by
  have he : volume u = 2^m * (2:ℝ)^(∑ i : Fin m, u (some i)) := by
    rw [volume,prod_pow_eq_pow_sum,sum_add_distrib]
    simp [pow_add,mul_comm]
  have hmin (z : ℝ) (hz : 0 < z) : (min 1 z)^β = min 1 (z^β) := by
    rcases le_total 1 z with h|h
    · rw [min_eq_left h,one_rpow,min_eq_left (one_le_rpow h hb.le)]
    rw [min_eq_right h,min_eq_right (rpow_le_one hz.le h hb.le)]
  rw [he,allowance,boxHeight,boxExtra,hmin _ (by positivity),scaleTerm,grade_gain,
    grade_cost,pow_add,pow_add,pow_mul]
  ring

variable {F : ℤ[X]} {p : Point} {s : Fin m → ℕ} {y l d : ℕ}

theorem Split.locate (h : Split F p s y l d) {T : ℕ} (hd : (d:ℝ) ≤ 2^T) :
    ∃ u : Scale m, s ∈ choices u ∧ InRange F m (boxHeight u) (allowance F.natDegree T u) p y := by
  let t (i : Fin m) := Nat.log 2 (s i)
  have he (w : Fin m → ℕ) : (2:ℝ)^grade w t ≤ (↑(∏ i, s i ^ w i):ℝ) := by
    suffices (2:ℕ)^grade w t ≤ ∏ i, s i ^ w i by exact_mod_cast this
    rw [pow_grade]
    exact prod_le_prod fun i _ => Nat.pow_le_pow_left (Nat.pow_log_le_self _ (h.positive i).ne') _
  have hh : (2:ℝ)^grade place t ≤ ht p := by
    have hu : (2:ℝ)^grade place t ≤ denom s := he place
    rw [h.den,Nat.cast_natAbs,Int.cast_abs] at hu
    exact hu.trans (le_max_right ..)
  have hp : (0:ℝ) < 2 ^ grade place t := by positivity
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near ((one_le_div hp).mpr hh) (by norm_num : (1:ℝ) < 2)
  let u : Scale m := fun i => i.elim n t
  have hH : boxHeight u = 2^n * (2:ℝ)^grade place t := by
    rw [boxHeight,heightIndex,pow_add]
    rfl
  refine ⟨u,Fintype.mem_piFinset.mpr (fun i => mem_range.mpr
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s i))),?_⟩
  apply h.inRange _ _ (by rw [hH]; positivity) (by unfold boxExtra; positivity) hd
    (show boxExtra F.natDegree u ≤ (extra F.natDegree s:ℝ) from he (padding F.natDegree))
  · rwa [hH,← le_div_iff₀ hp]
  rw [hH,← mul_assoc,← pow_succ']
  exact ((div_lt_iff₀ hp).mp hu).le

end PowerTwists
