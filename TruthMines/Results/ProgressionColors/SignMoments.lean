/-
Adapted from Danil Pokulevskii, E160Upper/SignMoments.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace TruthMines.Results.ProgressionColors.Mixing

open Finset Real


/-!
# Two-sided exponential moments for a random sign row

All expectations are finite sums with a cardinal factor on the right.
The moving denominator makes the same cosh estimate work at both signs.
-/

theorem sq_shift_scalar (t s x a : ℝ) (ht : t = 8 ∨ t = -8)
    (hs : 0 ≤ s) (hsa : s + a^2 ≤ 1) :
    (x^2+a^2)/(t+4*(s+a^2)) + (2*x*a/(t+4*(s+a^2)))^2/2 ≤
      x^2/(t+4*s) + a^2/t := by
  let y := t+4*(s+a^2)
  let z := t+4*s
  have ht0 : t ≠ 0 := by rcases ht with h|h <;> rw [h] <;> norm_num
  have hy : 0 < t*y := by
    unfold y; rcases ht with h|h <;> rw [h] <;> nlinarith [sq_nonneg a]
  have hz : 0 < t*z := by
    unfold z; rcases ht with h|h <;> rw [h] <;> nlinarith [sq_nonneg a]
  have hp : 0 ≤ (y+4*a^2)/z := by
    unfold y z
    rcases ht with h|h
    · exact div_nonneg (by nlinarith [sq_nonneg a]) (by linarith)
    · rw [← neg_div_neg_eq]; exact div_nonneg (by nlinarith) (by nlinarith [sq_nonneg a])
  have hy0 := (mul_ne_zero_iff.mp hy.ne').2
  have hz0 := (mul_ne_zero_iff.mp hz.ne').2
  have he : x^2/z + a^2/t - ((x^2+a^2)/y + (2*x*a/y)^2/2) =
      (2*a^2*x^2/y^2) * ((y+4*a^2)/z) + 4*(s+a^2)*a^2/(t*y) := by
    field_simp
    unfold y z
    ring
  apply sub_nonneg.mp
  rw [he]
  exact add_nonneg (mul_nonneg (by positivity) hp) (div_nonneg (by positivity) hy.le)

theorem sq_shift_pair (t s x a : ℝ) (ht : t = 8 ∨ t = -8)
    (hs : 0 ≤ s) (hsa : s + a^2 ≤ 1) :
    exp ((x+a)^2/(t+4*(s+a^2))) + exp ((x-a)^2/(t+4*(s+a^2))) ≤
      2 * exp (a^2/t) * exp (x^2/(t+4*s)) := by
  let y := t+4*(s+a^2)
  let A := (x^2+a^2)/y
  let B := 2*x*a/y
  have he := sq_shift_scalar t s x a ht hs hsa
  calc
    _ = 2 * (exp A * cosh B) := by
      rw [cosh_eq, show (x+a)^2/(t+4*(s+a^2)) = A + B by unfold A B y; ring,
        show (x-a)^2/(t+4*(s+a^2)) = A + -B by unfold A B y; ring, exp_add,exp_add]
      ring
    _ ≤ 2 * (exp A * exp (B^2/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq B)
        (exp_pos A).le) (by norm_num)
    _ = 2 * exp (A+B^2/2) := by rw [exp_add]
    _ ≤ 2 * exp (x^2/(t+4*s)+a^2/t) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num)
    _ = _ := by rw [exp_add]; ring

variable {D : ℕ}

abbrev Sign (D : ℕ) := Fin D → Bool

def coeff (b : Bool) : ℝ := if b then 1 else -1

def dot (ω : Sign D) (v : Fin D → ℝ) : ℝ := ∑ i, coeff (ω i) * v i

def flip (i : Fin D) : Equiv.Perm (Sign D) :=
  Equiv.piCongrRight (fun j => if j = i then Equiv.swap false true else Equiv.refl Bool)

theorem flip_at (i : Fin D) (ω : Sign D) : coeff (flip i ω i) = -coeff (ω i) := by
  change coeff ((if i = i then Equiv.swap false true else Equiv.refl Bool) (ω i)) = _
  rw [ite_eq_left rfl]
  cases ω i <;> simp [coeff]

theorem flip_ne {i j : Fin D} (h : j ≠ i) (ω : Sign D) : flip i ω j = ω j := by
  change (if j = i then Equiv.swap false true else Equiv.refl Bool) (ω j) = _
  rw [ite_eq_right h]; rfl

theorem row_moment_aux (v : Fin D → ℝ) (hv : ∑ i, v i^2 = 1)
    (t : ℝ) (ht : t = 8 ∨ t = -8) (s : Finset (Fin D)) :
    ∑ ω : Sign D, exp ((∑ i ∈ s, coeff (ω i)*v i)^2 / (t + 4*(∑ i ∈ s, v i^2))) ≤
      (Fintype.card (Sign D) : ℝ) * exp ((∑ i ∈ s, v i^2)/t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let S := ∑ i ∈ s, v i^2
    let x := fun ω : Sign D => ∑ i ∈ s, coeff (ω i)*v i
    let q := fun ω : Sign D => exp ((∑ i ∈ insert j s, coeff (ω i)*v i)^2 /
      (t+4*(∑ i ∈ insert j s,v i^2)))
    have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    have hSj : S + v j^2 ≤ 1 := by
      unfold S
      rw [add_comm, ← sum_insert (f := fun i => v i ^ 2) hj, ← hv]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hq (ω : Sign D) : q ω + q (flip j ω) ≤
        2*exp (v j^2/t) * exp ((x ω)^2/(t+4*S)) := by
      have he : x (flip j ω) = x ω := by
        apply sum_congr rfl
        intro i hi
        rw [flip_ne (by rintro rfl; contradiction : i ≠ j)]
      have hqi (w : Sign D) :
          q w = exp ((x w + coeff (w j) * v j)^2/(t + 4*(S+v j^2))) := by
        unfold q x S
        rw [sum_insert hj, sum_insert hj, add_comm (coeff (w j)*v j), add_comm (v j^2)]
      rw [hqi, hqi, he, flip_at]
      have hp := sq_shift_pair t S (x ω) (v j) ht hS hSj
      rcases (show coeff (ω j) = 1 ∨ coeff (ω j) = -1 by unfold coeff; split <;> simp) with h|h
      · simpa only [h,one_mul,neg_mul,← sub_eq_add_neg] using hp
      · rw [add_comm]
        simpa only [h,neg_neg,one_mul,neg_mul,← sub_eq_add_neg] using hp
    have hh := sum_le_sum (s := univ) (fun ω _ => hq ω)
    have he : ∑ ω, q (flip j ω) = ∑ ω, q ω :=
      Fintype.sum_equiv (flip j) _ _ (fun _ => rfl)
    rw [sum_add_distrib, he, ← two_mul, ← mul_sum] at hh
    change (∑ ω, q ω) ≤ _
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    apply hh.trans
    have hm := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2*exp (v j^2/t))
    apply hm.trans
    rw [sum_insert hj,add_div,exp_add]
    exact le_of_eq (by ring)

theorem row_moment (v : Fin D → ℝ) (hv : ∑ i, v i^2 = 1)
    (t : ℝ) (ht : t = 8 ∨ t = -8) :
    ∑ ω : Sign D, exp ((dot ω v)^2 / (t + 4)) ≤
      (Fintype.card (Sign D) : ℝ) * exp (1/t) := by
  simpa only [dot, hv, mul_one] using row_moment_aux v hv t ht univ

theorem tensor_moment {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (s : Finset ι)
    (g : Ω → ℝ) (c : ℝ)
    (h : ∑ ω, exp (g ω) ≤ (Fintype.card Ω : ℝ) * exp c) :
    ∑ w : ι → Ω, exp (∑ i ∈ s, g (w i)) ≤
      (Fintype.card (ι → Ω) : ℝ) * exp (s.card * c) := by
  classical
  let f (i : ι) (ω : Ω) : ℝ := if i ∈ s then exp (g ω) else 1
  have he (w : ι → Ω) : exp (∑ i ∈ s, g (w i)) = ∏ i, f i (w i) := by
    simp [f,Real.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  let b := fun i : ι => if i ∈ s then exp c else 1
  have hb (i : ι) : (∑ ω, f i ω) ≤ (Fintype.card Ω : ℝ) * b i := by
    by_cases hi : i ∈ s
    · simpa only [f,b,ite_eq_left hi] using h
    · simp [f,b,hi]
  apply (prod_le_prod₀ (fun i _ => sum_nonneg fun ω _ => by unfold f; split <;> positivity)
    (fun i _ => hb i)).trans
  rw [prod_mul_distrib]
  simp [b, Real.exp_nat_mul]

abbrev Block (n D : ℕ) := Fin n → Sign D

variable {n : ℕ}

def blockSq (w : Block n D) (v : Fin D → ℝ) : ℝ :=
  ∑ i, (dot (w i) v)^2

theorem block_moment (n : ℕ) (v : Fin D → ℝ) (hv : ∑ i, v i^2 = 1)
    (t : ℝ) (ht : t = 8 ∨ t = -8) :
    ∑ w : Block n D, exp (blockSq w v / (t+4)) ≤
      (Fintype.card (Block n D) : ℝ) * exp (n * (1/t)) := by
  simpa only [blockSq, sum_div, card_univ, Fintype.card_fin] using
    tensor_moment (univ : Finset (Fin n)) (fun ω => (dot ω v)^2/(t+4)) (1/t)
      (row_moment v hv t ht)

theorem weighted_block_moment {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (n : ℕ) (v : Fin D → ℝ) (hv : ∑ i, v i^2 = 1)
    (t : ℝ) (ht : t = 8 ∨ t = -8) :
    ∑ w : ι → Block n D, exp ((∑ i ∈ s, blockSq (w i) v)/(t+4)) ≤
      (Fintype.card (ι → Block n D) : ℝ) * exp (s.card * (n * (1/t))) := by
  simpa only [sum_div] using tensor_moment s (fun w : Block n D => blockSq w v/(t+4))
    (n*(1/t)) (block_moment n v hv t ht)

end TruthMines.Results.ProgressionColors.Mixing
