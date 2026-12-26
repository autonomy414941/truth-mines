module

public import TruthMines.Results.UserGap.Joint

/-!
# An explicit positive saving below the fair-binomial entropy
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

def boost (h : ℕ) := min (gain h) (improvement h) / 2

def gap (h : ℕ) :=
  let β := boost h
  (gain h-t β)*saving h β / (gain h-t β+drift h β)

variable {h n : ℕ} {R : Fin h → Type} {β : ℝ}

private theorem t_bounds (hβ : 0 ≤ β) : fraction β ≤ t β ∧ t β ≤ β := by
  have hp : 0 < 1+β := by positivity
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have he : fraction β = 1-(1+β)⁻¹ := by unfold fraction; field_simp; ring
  rw [he,t]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

private theorem saving_pos (hβ : 0 < β) (hb : β < improvement h) : 0 < saving h β := by
  have hq := q_pos h
  have hf : 0 < fraction β := div_pos hβ (by positivity)
  have he : fraction β*(1+β) = β := div_mul_cancel₀ _ (by positivity)
  have hh := log_le_sub_one_of_pos (show 0 < 1+β*q h by positivity)
  unfold saving cost
  linarith only [mul_lt_mul_of_pos_right hb (mul_pos hf hq),
    mul_le_mul_of_nonneg_right (t_bounds hβ.le).1 hq.le, hh,
    congrArg (· * q h) he]

private theorem drift_nonneg (hh : 3 ≤ h) (hβ : 0 ≤ β) : 0 ≤ drift h β := by
  have hf : fraction β ≤ 1 := (div_le_one (by positivity : 0 < 1+β)).mpr (by linarith)
  have hi : improvement h ≤ slope h := by
    unfold improvement
    linarith only [loss_nonneg h,mul_nonneg (slope_pos hh).le (q_pos h).le]
  exact sub_nonneg.mpr (le_trans
    (mul_le_of_le_one_right (improvement_pos hh).le hf) hi)

private theorem parameters (hh : 3 ≤ h) :
    0 < boost h ∧ 0 < gain h-t (boost h) ∧ 0 ≤ drift h (boost h) ∧ 0 < saving h (boost h) := by
  have hp := gain_pos h
  have hi := improvement_pos hh
  have hβ : 0 < boost h := by unfold boost; positivity
  have hu : boost h < min (gain h) (improvement h) := half_lt_self (by positivity)
  exact ⟨hβ,sub_pos.mpr ((t_bounds hβ.le).2.trans_lt (hu.trans_le (min_le_left ..))),
    drift_nonneg hh hβ.le,saving_pos hβ (hu.trans_le (min_le_right ..))⟩

theorem gap_pos (hh : 3 ≤ h) : 0 < gap h := by
  obtain ⟨_,hg,hd,hs⟩ := parameters hh
  exact div_pos (mul_pos hg hs) (add_pos_of_pos_of_nonneg hg hd)

private theorem combine (S a b n H r d : ℝ) (hp : 0 < S) (ha : 0 < a) (hb : 0 ≤ b)
    (hu : S*(log S-n*H) ≤ -a*d)
    (hv : S*(log S-n*H) ≤ b*d-S*(n*r)) :
    log S ≤ n*(H-a*r/(a+b)) := by
  have hc : 0 < a+b := by positivity
  rw [mul_sub, ← mul_div_assoc,le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ hc]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hu hb,mul_le_mul_of_nonneg_left hv ha.le]

variable [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] {X : Books R n}

theorem partition_bound (hd : Decodes X) (hh : 3 ≤ h) :
    log (partition X (t (boost h))) ≤ n*(benchmark h-gap h) := by
  obtain ⟨hβ,hg,hd',_⟩ := parameters hh
  exact combine _ _ _ _ _ _ _ (partition_pos ..) hg hd' (plain X hd _) (marked X hd hh hβ.le)

theorem product_bound (hd : Decodes X) (hh : 3 ≤ h) :
    log (Fintype.card (Messages R)) ≤ n*(benchmark h-gap h) := by
  obtain ⟨s,hs⟩ := favorable X (t (boost h))
  exact (log_le_log (by positivity) hs).trans (partition_bound (hd.orient s) hh)

/-- A uniform strict rate gap at each number of users, for independently
chosen messages and noiseless integer sums. Natural logarithms throughout. -/
theorem binary_adder_gap_proof (h : ℕ) (hh : 3 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (a : Fin h → ℕ), (∀ i, 0 < a i) →
      ∀ X : (i : Fin h) → Fin (a i) → Fin n → Bool,
        Injective (fun z : (i : Fin h) → Fin (a i) ↦
          fun j : Fin n ↦ ∑ i, (X i (z i) j).toNat) →
          log (∏ i, (a i:ℝ)) ≤ n*(benchmark h-ε) := by
  refine ⟨gap h,gap_pos hh,?_⟩
  intro n a ha X hd
  let R (i) := Fin (a i)
  let : ∀ i, Nonempty (R i) := fun i ↦ ⟨⟨0,ha i⟩⟩
  have he := product_bound (R := R) (X := X) hd hh
  simpa [Messages,R,Fintype.card_pi] using he

end TruthMines.Results.UserGap
