module

public import TruthMines.Results.SevenQuadratics.Rational
public import TruthMines.Results.SevenQuadratics.Window

/-!
A positive majorant on a whole period, with transform supported on a
short interval. It replaces sharp cutoffs in the last two variables.
-/

@[expose] public section

open Finset ZMod
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X M : ℕ} [NeZero M] [NeZero X]

def Near (k : Sample M X) (v c : ℤ) (D : ℕ) : Prop :=
  ∃ e : ℤ, |e| ≤ (D:ℤ)*M*X ∧ k * (v : Sample M X) = ((c+e : ℤ) : Sample M X)

def central (k : Sample M X) (v : ℤ) := Near k v 0 1

lemma period_ge (M X : ℕ) [NeZero M] [NeZero X] : X ≤ Period M X :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos M) (NeZero.pos X))

lemma period_sub (M X : ℕ) [NeZero M] [NeZero X] :
    interval X ⊆ interval (Period M X) :=
  Icc_subset_Icc le_rfl (by exact_mod_cast period_ge M X)

def kernelSum (M X : ℕ) [NeZero M] [NeZero X] (y : ℤ) : ℂ :=
  ∑ t ∈ interval X, wave (t:Sample M X) y

def majorant (M X : ℕ) [NeZero M] [NeZero X] (y : ℤ) :=
  4/(X:ℝ)^2 * ‖kernelSum M X y‖^2

lemma kernel_major (hM : 32 ≤ M) {y : ℤ} (hy : y ∈ interval X) :
    1 ≤ majorant M X y := by
  have hm : (32:ℝ) ≤ M := by exact_mod_cast hM
  have hx := qpos X
  have h : ‖kernelSum M X y - (X:ℂ)‖ ≤ (X:ℝ)/2 := by
    have hs : (X:ℂ) = ∑ _t ∈ interval X, (1:ℂ) := by simp
    rw [kernelSum,hs,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ interval X, (1/2:ℝ) := by
        apply sum_le_sum
        intro t ht
        refine (wave_change _ _).trans ?_
        have ht' : |(t:ℝ)| ≤ X := by exact_mod_cast abs_interval ht
        have hy' : |(y:ℝ)| ≤ X := by exact_mod_cast abs_interval hy
        unfold Period
        push_cast
        calc
          _ ≤ 16 * (X:ℝ) * X / (32*X*X) := by gcongr
          _ = _ := by field_simp; norm_num
      _ = _ := by rw [sum_const,card_interval,nsmul_eq_mul]; ring
  have hl := norm_sub_norm_le (X:ℂ) (kernelSum M X y)
  rw [Complex.norm_natCast,norm_sub_rev] at hl
  have he : (X:ℝ)/2 ≤ ‖kernelSum M X y‖ := by linarith
  calc
    (1:ℝ) = 4/(X:ℝ)^2 * ((X:ℝ)/2)^2 := by field_simp; norm_num
    _ ≤ _ := by unfold majorant; gcongr

lemma sum_orthogonal {L : ℕ} [NeZero L] (k : ZMod L) (a t u : ℤ) :
    ∑ y ∈ interval L, wave (t : ZMod L) y * conj (wave (u : ZMod L) y) * wave k (y*a) =
      if k * (a:ZMod L) = ((u-t:ℤ) : ZMod L) then (L:ℂ) else 0 := by
  let v : ZMod L := k * (a:ZMod L) - ((u-t:ℤ) : ZMod L)
  calc
    _ = ∑ y ∈ interval L, stdAddChar ((y:ZMod L)*v) := by
      apply sum_congr rfl
      intro y _
      rw [wave_apply,wave_apply,wave_apply, ← char_sub, ← AddChar.map_add_eq_mul]
      congr 1
      unfold v
      push_cast
      ring
    _ = _ := by
      rw [sum_interval (fun r : ZMod L ↦ stdAddChar (r*v)),ortho]
      simp only [v,sub_eq_zero]

lemma majorant_transform (k : Sample M X) (a : ℤ) :
    transform (wave k) (interval (Period M X)) (majorant M X) a =
    4/(X:ℂ)^2 * ∑ t ∈ interval X, ∑ u ∈ interval X,
      if k * (a:Sample M X) = ((u-t:ℤ) : Sample M X) then (Period M X : ℂ) else 0 := by
  simp only [transform,majorant,kernelSum,Complex.ofReal_mul,Complex.ofReal_div,expand_sq]
  simp only [Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  simp only [mul_assoc (G := ℂ), ← mul_sum]
  congr 1
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  exact sum_congr rfl fun u _ ↦ sum_orthogonal k a t u

lemma fejer_window (hM : 32 ≤ M) (k : Sample M X) :
    Window (wave k) (interval X) (interval (Period M X)) (majorant M X)
      (4 * (M:ℝ) * X) (central k) := by
  refine ⟨period_sub M X,fun _ ↦ kernel_major hM,fun _ _ ↦ by unfold majorant; positivity,?_,?_⟩
  · intro a
    rw [majorant_transform,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
    have hx := qpos X
    calc
      _ ≤ 4 / (X:ℝ)^2 * ∑ _t ∈ interval X, (Period M X:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro t _
        let U := (interval X).filter fun u : ℤ ↦
          k * (a:Sample M X) = ((u-t:ℤ) : Sample M X)
        have hu : #U ≤ 1 := by
          apply card_le_one.mpr
          intro u hu v hv
          rw [mem_filter] at hu hv
          apply residue_inj (period_sub M X hu.1) (period_sub M X hv.1)
          have he := hu.2.symm.trans hv.2
          rw [Int.cast_sub,Int.cast_sub] at he
          exact sub_left_inj.mp he
        rw [← sum_filter,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,
          Complex.norm_natCast]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hu)
      _ = _ := by
        rw [sum_const,card_interval,nsmul_eq_mul]
        unfold Period
        push_cast
        field_simp
  · intro a ha
    rw [majorant_transform]
    suffices h : ∀ t ∈ interval X, ∀ u ∈ interval X,
        k * (a:Sample M X) ≠ ((u-t:ℤ) : Sample M X) by
      rw [sum_eq_zero (fun t ht ↦ sum_eq_zero fun u hu ↦ ite_eq_right (h t ht u hu)),mul_zero]
    intro t ht u hu he
    apply ha
    refine ⟨u-t,?_,by rw [zero_add]; exact he⟩
    have := mem_Icc.mp hu
    have := mem_Icc.mp ht
    have hmx : (X:ℤ) ≤ M*(X:ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left X (NeZero.pos M)
    rw [Nat.cast_one,one_mul,abs_le]
    omega

end TruthMines.Results.SevenQuadratics
