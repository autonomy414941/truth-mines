module

public import TruthMines.Core.InformationTheory.UniformAverage
public import TruthMines.Core.Complexity.SubexponentialSAT.BinarySchedule
public import TruthMines.Core.Complexity.SubexponentialSAT.SpectralReplacement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Deterministic balancing of variable and factor schedules by collision
potentials. All averages are over finite explicitly enumerable binary
matrix seeds. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators
open Finset
open TruthMines.Core.InformationTheory.UniformAverage

section Collisions

variable {X A S : Type} [Fintype X] [Fintype A] [Fintype S]

private lemma avg_sum {ι : Type} (I : Finset ι) (f : S → ι → ℝ) :
    avg (fun s => ∑ i ∈ I, f s i) = ∑ i ∈ I, avg (fun s => f s i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Number of indices with a specified label. -/
noncomputable def bucketSize (f : X → A) (a : A) : ℝ :=
  ∑ x, ind (f x = a)

private lemma bucketSize_sum (f : X → A) :
    ∑ a, bucketSize f a = (Fintype.card X : ℝ) := by
  classical
  unfold bucketSize
  rw [Finset.sum_comm]
  have h (x : X) : ∑ a : A, ind (f x = a) = 1 := by
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro a ha hne
      exact ind_false (Ne.symm hne)
    · simp
  simp [h]

omit [Fintype A] in
theorem bucketSize_eq_card [DecidableEq A] (f : X → A) (a : A) :
    bucketSize f a = ((univ.filter fun x => f x = a).card : ℝ) := by
  classical
  unfold bucketSize
  symm
  calc
    _ = ∑ _ ∈ univ.filter (fun x => f x = a), (1 : ℝ) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro x hx
      by_cases h : f x = a <;> simp [ind, h]

private lemma bucketSize_sq_sum (f : X → A) :
    ∑ a, bucketSize f a ^ 2 = ∑ x : X, ∑ y : X, ind (f x = f y) := by
  classical
  unfold bucketSize
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_eq_single (f x)]
  · by_cases h : f x = f y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a ha hne
    rw [ind_false (Ne.symm hne), mul_zero]
  · simp

/-- The squared imbalance penalty relative to perfectly even buckets. -/
noncomputable def bucketVariance (f : X → A) : ℝ :=
  ∑ a, (bucketSize f a - (Fintype.card X : ℝ) / Fintype.card A) ^ 2

lemma bucketVariance_nonneg (f : X → A) : 0 ≤ bucketVariance f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_bucketVariance (f : X → A) (a : A) :
    (bucketSize f a - (Fintype.card X : ℝ) / Fintype.card A) ^ 2 ≤
      bucketVariance f := by
  exact Finset.single_le_sum (f := fun a : A =>
    (bucketSize f a - (Fintype.card X : ℝ) / Fintype.card A) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

/-- Express squared imbalance by actual pair collisions. -/
theorem bucketVariance_eq_collisions [Nonempty A] (f : X → A) :
    bucketVariance f =
      (∑ x : X, ∑ y : X, ind (f x = f y)) -
        (Fintype.card X : ℝ) ^ 2 / Fintype.card A := by
  let c : ℝ := (Fintype.card X : ℝ) / Fintype.card A
  unfold bucketVariance
  change (∑ a, (bucketSize f a - c) ^ 2) = _
  have h (a : A) : (bucketSize f a - c) ^ 2 =
      bucketSize f a ^ 2 - (2 * c) * bucketSize f a + c ^ 2 := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bucketSize_sum, bucketSize_sq_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, card_univ]
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  dsimp [c]
  field_simp
  ring

/-- If the only exceptional pairs have a specified bad-pair predicate,
then the average imbalance is bounded by the number of bad pairs.
No independence of three or more labels is required. -/
theorem avg_bucketVariance_le [Nonempty S] [Nonempty A]
    (f : S → X → A) (bad : X → X → Prop)
    (hgood : ∀ x y, ¬bad x y →
      avg (fun s => ind (f s x = f s y)) = 1 / Fintype.card A) :
    avg (fun s => bucketVariance (f s)) ≤ ∑ x : X, ∑ y : X, ind (bad x y) := by
  classical
  simp_rw [bucketVariance_eq_collisions, avg_sub, avg_sum, avg_const]
  have hbound (x y : X) : avg (fun s => ind (f s x = f s y)) ≤
      1 / Fintype.card A + ind (bad x y) := by
    by_cases hb : bad x y
    · rw [ind_true hb]
      have hav : avg (fun s => ind (f s x = f s y)) ≤ 1 := by
        rw [← avg_const (α := S) 1]
        exact avg_mono fun _ => ind_le_one _
      exact hav.trans (le_add_of_nonneg_left (by positivity))
    · rw [hgood x y hb, ind_false hb, add_zero]
  have h : ∑ x : X, ∑ y : X, avg (fun s => ind (f s x = f s y)) ≤
      ∑ x : X, ∑ y : X, (1 / Fintype.card A + ind (bad x y)) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hbound x y
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_univ] at h
  have heq : (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (1 / Fintype.card A)) =
      (Fintype.card X : ℝ) ^ 2 / Fintype.card A := by ring
  rw [heq] at h
  linarith

/-- A variance bound yields twice-average load, when there are enough
indices for the desired bucket count. -/
theorem bucketSize_le_double [Nonempty A] (f : X → A) (c : ℝ) (_hc : 0 ≤ c)
    (hvar : bucketVariance f ≤ c * Fintype.card X)
    (hsize : c * (Fintype.card A : ℝ) ^ 2 ≤ Fintype.card X)
    (a : A) :
    bucketSize f a ≤ 2 * (Fintype.card X : ℝ) / Fintype.card A := by
  have hd : 0 < (Fintype.card A : ℝ) := by positivity
  have hx : 0 ≤ (Fintype.card X : ℝ) := by positivity
  have hsq := (sq_le_bucketVariance f a).trans hvar
  have hbound : c * Fintype.card X ≤
      ((Fintype.card X : ℝ) / Fintype.card A) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsize hx]
  have hs := hsq.trans hbound
  have hp : 0 ≤ (Fintype.card X : ℝ) / Fintype.card A := div_nonneg hx hd.le
  have hh := le_of_sq_le_sq hs hp
  rw [mul_div_assoc]
  linarith

end Collisions

section HashAverages

theorem avg_binarySchedule_collision {Q s d : ℕ} (x y : Fin d → ZMod 2) (hxy : x ≠ y) :
    avg (fun seed : BinaryScheduleSeed Q s d =>
      ind (binarySchedule seed x = binarySchedule seed y)) =
      1 / (((2 : ℝ) ^ s) ^ Q) := by
  classical
  have h := binarySchedule_collision_count (Q := Q) (s := s) x y hxy
  have hr : (∑ seed : BinaryScheduleSeed Q s d,
      ind (binarySchedule seed x = binarySchedule seed y)) =
        (((2 : ℝ) ^ d / 2) ^ s) ^ Q := by
    calc
      _ = ((∑ seed : BinaryScheduleSeed Q s d,
          (if binarySchedule seed x = binarySchedule seed y then 1 else 0) : ℚ) : ℝ) := by
        push_cast
        apply sum_congr rfl
        intro seed hs
        by_cases hxy' : binarySchedule seed x = binarySchedule seed y <;> simp [ind, hxy']
      _ = _ := by rw [h]; push_cast; norm_num
  rw [avg, hr, binaryScheduleSeed_card]
  push_cast
  rw [pow_mul, div_pow, div_pow]
  field_simp

theorem avg_binarySchedule_node_collision {Q s d : ℕ} (t : Fin Q)
    (x y : Fin d → ZMod 2) (hxy : x ≠ y) :
    avg (fun seed : BinaryScheduleSeed Q s d =>
      ind (binarySchedule seed x t = binarySchedule seed y t)) =
      1 / (2 : ℝ) ^ s := by
  classical
  have h := binarySchedule_node_collision_count (s := s) t x y hxy
  have hr : (∑ seed : BinaryScheduleSeed Q s d,
      ind (binarySchedule seed x t = binarySchedule seed y t)) =
      ((2 : ℝ) ^ d / 2) ^ s * (((2 : ℝ) ^ d) ^ s) ^ (Q - 1) := by
    calc
      _ = ((∑ seed : BinaryScheduleSeed Q s d,
          (if binarySchedule seed x t = binarySchedule seed y t then 1 else 0) : ℚ) : ℝ) := by
        push_cast
        apply sum_congr rfl
        intro seed hs
        by_cases hxy' : binarySchedule seed x t = binarySchedule seed y t <;> simp [ind, hxy']
      _ = _ := by rw [h]; push_cast; norm_num
  rw [avg, hr, binaryScheduleSeed_card]
  push_cast
  rw [pow_mul, div_pow]
  have hQ : Q - 1 + 1 = Q := by have := t.isLt; omega
  have he : (((2 : ℝ) ^ d) ^ s) ^ Q =
      ((2 : ℝ) ^ d) ^ s * (((2 : ℝ) ^ d) ^ s) ^ (Q - 1) := by
    rw [← pow_succ', hQ]
  rw [he]
  field_simp

end HashAverages

section Incidences

open scoped BigOperators

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

/-- Binary words can be encoded as ordinary finite color labels. -/
noncomputable def binaryColors (s : ℕ) : (Fin s → ZMod 2) ≃ Fin (2 ^ s) :=
  Fintype.equivOfCardEq (by simp)

/-- The actual schedule obtained from a matrix seed and a binary index. -/
noncomputable def colorSchedule {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d)
    (x : Fin d → ZMod 2) : Fin Q → Fin (2 ^ s) :=
  fun t => binaryColors s (binarySchedule seed x t)

private lemma colorSchedule_eq_iff {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d)
    (x y : Fin d → ZMod 2) :
    colorSchedule seed x = colorSchedule seed y ↔
      binarySchedule seed x = binarySchedule seed y := by
  simp [funext_iff, colorSchedule]

private lemma colorSchedule_node_eq_iff {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d)
    (t : Fin Q) (x y : Fin d → ZMod 2) :
    colorSchedule seed x t = colorSchedule seed y t ↔
      binarySchedule seed x t = binarySchedule seed y t := by
  simp [colorSchedule]

private lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Average of independent product indicators over two finite seed
families. -/
private lemma avg_prod_ind {S T : Type} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    (p : S → Prop) (q : T → Prop) :
    avg (fun z : S × T => ind (p z.1 ∧ q z.2)) =
      avg (fun u => ind (p u)) * avg (fun v => ind (q v)) := by
  rw [avg_prod]
  simp_rw [ind_and, avg_const_mul]
  simp_rw [mul_comm (ind _), avg_const_mul]
  ring

/-- The paired incidence label, constructed from separate variable and
factor indices and separate binary seeds. -/
noncomputable def pairedSchedule {Q s dv de : ℕ}
    (vCode : V ↪ (Fin dv → ZMod 2)) (eCode : E ↪ (Fin de → ZMod 2))
    (var : I → V) (factor : I → E)
    (seed : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) (i : I) :
    ArrayLabel (Fin Q) (Fin (2 ^ s)) :=
  fun t => (colorSchedule seed.1 (vCode (var i)) t,
    colorSchedule seed.2 (eCode (factor i)) t)

omit [Fintype V] [Fintype E] [Fintype I] in
private lemma pairedSchedule_collision {Q s dv de : ℕ}
    (vCode : V ↪ (Fin dv → ZMod 2)) (eCode : E ↪ (Fin de → ZMod 2))
    (var : I → V) (factor : I → E) (i j : I)
    (hv : var i ≠ var j) (he : factor i ≠ factor j) :
    avg (fun seed : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de =>
      ind (pairedSchedule vCode eCode var factor seed i =
        pairedSchedule vCode eCode var factor seed j)) =
      1 / Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s))) := by
  have h (z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) :
      pairedSchedule vCode eCode var factor z i = pairedSchedule vCode eCode var factor z j ↔
        binarySchedule z.1 (vCode (var i)) = binarySchedule z.1 (vCode (var j)) ∧
        binarySchedule z.2 (eCode (factor i)) = binarySchedule z.2 (eCode (factor j)) := by
    simp [pairedSchedule, funext_iff, Prod.mk.injEq, colorSchedule, forall_and]
  simp_rw [h]
  rw [avg_prod_ind (fun z : BinaryScheduleSeed Q s dv =>
      binarySchedule z (vCode (var i)) = binarySchedule z (vCode (var j)))
      (fun z : BinaryScheduleSeed Q s de =>
        binarySchedule z (eCode (factor i)) = binarySchedule z (eCode (factor j))),
    avg_binarySchedule_collision _ _ (vCode.injective.ne hv),
    avg_binarySchedule_collision _ _ (eCode.injective.ne he)]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, ArrayLabel]
  rw [mul_pow]
  ring

omit [Fintype V] in
private lemma variableSchedule_collision {Q s dv de : ℕ}
    (vCode : V ↪ (Fin dv → ZMod 2)) (t : Fin Q) (v w : V) (hvw : v ≠ w) :
    avg (fun z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de =>
      ind (colorSchedule z.1 (vCode v) t = colorSchedule z.1 (vCode w) t)) =
        1 / Fintype.card (Fin (2 ^ s)) := by
  simp_rw [colorSchedule_node_eq_iff]
  rw [avg_prod]
  simp only [avg_const, avg_binarySchedule_node_collision t _ _ (vCode.injective.ne hvw)]
  simp

omit [Fintype E] in
/-- Simultaneously balance incidence labels and variable groups using
only the explicit polynomial-size seed search. The fiber-degree bounds
refer to actual distinct incidences, and may differ for variables and
factors. -/
theorem exists_balanced_binary_schedules [DecidableEq V] [DecidableEq E]
    {Q s dv de kv ke : ℕ} (hQ : 0 < Q)
    (hI : 0 < Fintype.card I) (hV : 0 < Fintype.card V)
    (vCode : V ↪ (Fin dv → ZMod 2)) (eCode : E ↪ (Fin de → ZMod 2))
    (var : I → V) (factor : I → E)
    (hv : ∀ v, (univ.filter fun i : I => var i = v).card ≤ kv)
    (he : ∀ e, (univ.filter fun i : I => factor i = e).card ≤ ke)
    (hM : (kv + ke + 1) * Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s))) ^ 2 ≤ Fintype.card I)
    (hN : (kv + ke + 1) * Q * (2 ^ s) ^ 2 ≤ Fintype.card V) :
    ∃ z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de,
      (∀ a : ArrayLabel (Fin Q) (Fin (2 ^ s)),
        bucketSize (pairedSchedule vCode eCode var factor z) a ≤
          2 * (Fintype.card I : ℝ) /
            Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s)))) ∧
      ∀ t : Fin Q, ∀ g : Fin (2 ^ s),
        bucketSize (fun v => colorSchedule z.1 (vCode v) t) g ≤
          2 * (Fintype.card V : ℝ) / (2 : ℝ) ^ s := by
  classical
  let S := BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de
  let f : S → I → ArrayLabel (Fin Q) (Fin (2 ^ s)) :=
    pairedSchedule vCode eCode var factor
  let g (t : Fin Q) (z : S) (v : V) := colorSchedule z.1 (vCode v) t
  let M : ℝ := Fintype.card I
  let N : ℝ := Fintype.card V
  let C : ℝ := kv + ke + 1
  have hMp : 0 < M := by dsimp [M]; exact_mod_cast hI
  have hNp : 0 < N := by dsimp [N]; exact_mod_cast hV
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have havF : avg (fun z : S => bucketVariance (f z)) ≤ (kv + ke : ℝ) * M := by
    refine (avg_bucketVariance_le f (fun i j => var i = var j ∨ factor i = factor j) ?_).trans ?_
    · intro i j h
      exact pairedSchedule_collision vCode eCode var factor i j
        (fun hv => h (Or.inl hv)) (fun he => h (Or.inr he))
    · calc
        _ ≤ ∑ i : I, ∑ j : I, (ind (var j = var i) + ind (factor j = factor i)) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          rw [eq_comm (a := var j), eq_comm (a := factor j)]
          exact ind_or_le _ _
        _ ≤ _ := by
          have hv' (i : I) : bucketSize var (var i) ≤ (kv : ℝ) := by
            rw [bucketSize_eq_card]
            exact_mod_cast hv (var i)
          have he' (i : I) : bucketSize factor (factor i) ≤ (ke : ℝ) := by
            rw [bucketSize_eq_card]
            exact_mod_cast he (factor i)
          calc
            _ ≤ ∑ _ : I, ((kv : ℝ) + ke) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [Finset.sum_add_distrib]
              exact add_le_add (hv' i) (he' i)
            _ = _ := by simp [M]; ring
  have havG (t : Fin Q) : avg (fun z : S => bucketVariance (g t z)) ≤ N := by
    refine (avg_bucketVariance_le (g t) (fun v w => v = w) ?_).trans ?_
    · intro v w h
      exact variableSchedule_collision (de := de) vCode t v w h
    · have h (v : V) : ∑ w : V, ind (v = w) = 1 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hne
          exact ind_false (Ne.symm hne)
        · simp
      simp [h, N]
  let G (z : S) : ℝ := ∑ t : Fin Q, bucketVariance (g t z)
  have hav_G : avg G ≤ (Q : ℝ) * N := by
    rw [show avg G = ∑ t : Fin Q, avg (fun z : S => bucketVariance (g t z)) from
      avg_sum univ (fun z t => bucketVariance (g t z))]
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin Q))) (fun t _ => havG t)
  let P (z : S) : ℝ := (1 / M) * bucketVariance (f z) + (1 / ((Q : ℝ) * N)) * G z
  have hp : avg P ≤ C := by
    unfold P
    rw [avg_add, avg_const_mul, avg_const_mul]
    calc
      _ ≤ (1 / M) * ((kv + ke : ℝ) * M) +
          (1 / ((Q : ℝ) * N)) * ((Q : ℝ) * N) :=
        add_le_add (mul_le_mul_of_nonneg_left havF (by positivity))
          (mul_le_mul_of_nonneg_left hav_G (by positivity))
      _ = C := by unfold C; field_simp
  obtain ⟨z, hz⟩ := exists_le_avg P
  have hP : P z ≤ C := hz.trans hp
  have hF : bucketVariance (f z) ≤ C * M := by
    have hn : 0 ≤ G z := sum_nonneg fun _ _ => bucketVariance_nonneg _
    have h1 : (1 / M) * bucketVariance (f z) ≤ C :=
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hn)).trans hP
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hMp] at h1
    exact h1
  have hG : G z ≤ C * ((Q : ℝ) * N) := by
    have h1 : (1 / ((Q : ℝ) * N)) * G z ≤ C :=
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (bucketVariance_nonneg _))).trans hP
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (mul_pos hQp hNp)] at h1
    exact h1
  refine ⟨z, fun a => bucketSize_le_double (f z) C (by positivity) hF ?_ a, ?_⟩
  · dsimp [C]
    exact_mod_cast hM
  · intro t a
    have h1 : bucketVariance (g t z) ≤ G z :=
      Finset.single_le_sum (f := fun t : Fin Q => bucketVariance (g t z))
        (fun _ _ => bucketVariance_nonneg _) (mem_univ t)
    have h2 : bucketVariance (g t z) ≤ (C * Q) * N := by
      simpa [mul_assoc] using h1.trans hG
    have h3 : C * Q * (Fintype.card (Fin (2 ^ s)) : ℝ) ^ 2 ≤ N := by
      rw [Fintype.card_fin]
      dsimp [C, N]
      exact_mod_cast hN
    simpa using bucketSize_le_double (g t z) (C * Q) (by positivity) h2 h3 a

end Incidences

end TruthMines.Core.Complexity.SubexponentialSAT
