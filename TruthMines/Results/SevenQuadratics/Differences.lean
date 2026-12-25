module

public import TruthMines.Results.SevenQuadratics.Waves

/-!
One and two dimensional summation by parts. The mixed first difference
of a bilinear phase has the same size bound even for a square term
obtained by setting both variables equal.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X J : ℕ}

lemma telescope (F : ℤ → ℂ) {x : ℤ} (hx : x ∈ interval X) :
    (∑ a ∈ range X, if (a:ℤ)+1 ≤ x then F (a+1) - F a else 0) = F x - F 0 := by
  have hx' := mem_Icc.mp hx
  have he : (range X).filter (fun a : ℕ ↦ (a:ℤ)+1 ≤ x) = range x.toNat := by
    ext a
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Int.toNat_of_nonneg (by omega : 0 ≤ x)]
    using sum_range_sub (fun a ↦ F a) x.toNat

def mixed (χ : AddChar ℤ ℂ) (c : ℤ) (a b : ℕ) :=
  (χ (c*(a+1)*(b+1)) - χ (c*(a+1)*b)) - (χ (c*a*(b+1)) - χ (c*a*b))

lemma telescope_two (χ : AddChar ℤ ℂ) (c : ℤ) {x y : ℤ}
    (hx : x ∈ interval X) (hy : y ∈ interval X) :
    χ (c*x*y) = 1 + ∑ a ∈ range X, ∑ b ∈ range X,
      if (a:ℤ)+1 ≤ x ∧ (b:ℤ)+1 ≤ y then mixed χ c a b else 0 := by
  have h (a : ℕ) :
      (∑ b ∈ range X, if (a:ℤ)+1 ≤ x ∧ (b:ℤ)+1 ≤ y then mixed χ c a b else 0) =
      if (a:ℤ)+1 ≤ x then χ (c*(a+1)*y) - χ (c*a*y) else 0 := by
    by_cases ha : (a:ℤ)+1 ≤ x
    · simp only [ha,true_and,ite_true,mixed]
      have h' := telescope (fun z ↦ χ (c*(a+1)*z) - χ (c*a*z)) hy
      simp only [mul_zero,sub_self,sub_zero] at h'
      refine Eq.trans ?_ h'
      apply sum_congr rfl
      intro b _
      split <;> ring
    simp [ha]
  simp_rw [h]
  have h' := telescope (fun z ↦ χ (c*z*y)) hx
  simp only [mul_zero,zero_mul,AddChar.map_zero_eq_one] at h'
  rw [h']
  ring

lemma mixed_identity (χ : AddChar ℤ ℂ) (c : ℤ) (a b : ℕ) :
    mixed χ c a b = χ (c*a*b) *
      ((χ (c*a) - 1) * (χ (c*b) - 1) + χ (c*a) * χ (c*b) * (χ c - 1)) := by
  unfold mixed
  rw [show c*(a+1)*(b+1) = c*a*b + c*a + c*b + c by ring,
    show c*(a+1)*b = c*a*b + c*b by ring, show c*a*(b+1) = c*a*b + c*a by ring]
  simp only [AddChar.map_add_eq_mul]
  ring

def Slow (χ : AddChar ℤ ℂ) (X J : ℕ) : Prop :=
  (∀ t, ‖χ t‖ = 1) ∧ ∀ t : ℤ, ‖χ t - 1‖ ≤ 16 * |(t:ℝ)| * (J+1) / (X:ℝ)^2

def diffCost (c : ℤ) : ℝ := (16 * |(c:ℝ)|)^2 + 16 * |(c:ℝ)|

lemma diffCost_nonneg (c : ℤ) : 0 ≤ diffCost c := by unfold diffCost; positivity

lemma mixed_bound {χ : AddChar ℤ ℂ} (h : Slow χ X J) (c : ℤ) {a b : ℕ}
    (ha : a ∈ range X) (hb : b ∈ range X) :
    ‖mixed χ c a b‖ ≤ diffCost c * ((J:ℝ)+1)^2 / (X:ℝ)^2 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (mem_range.mp ha)
  let R := 16 * |(c:ℝ)|
  have hv (t : ℕ) (ht : t ∈ range X) :
      ‖χ (c*t) - 1‖ ≤ R * ((J:ℝ)+1) / X := by
    refine (h.2 _).trans ?_
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
    calc
      _ ≤ 16 * (|(c:ℝ)| * X) * (J+1) / (X:ℝ)^2 := by
        have := (mem_range.mp ht).le
        gcongr
      _ = _ := by unfold R; field_simp
  rw [mixed_identity,norm_mul,h.1,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,h.1,h.1,mul_one,one_mul]
  have hr : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ (R * ((J:ℝ)+1) / X) * (R * ((J:ℝ)+1) / X) + R * ((J:ℝ)+1) / (X:ℝ)^2 :=
      add_le_add (mul_le_mul (hv _ ha) (hv _ hb) (norm_nonneg _) (by positivity)) (h.2 c)
    _ ≤ (R * ((J:ℝ)+1) / X) * (R * ((J:ℝ)+1) / X) + R * ((J:ℝ)+1)^2 / (X:ℝ)^2 := by
      have : (J:ℝ)+1 ≤ ((J:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) J]
      gcongr
    _ = _ := by unfold diffCost R; ring

end TruthMines.Results.SevenQuadratics
