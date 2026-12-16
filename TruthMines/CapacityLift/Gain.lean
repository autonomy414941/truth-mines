module

public import TruthMines.CapacityLift.Insert
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The gain is uniform in the length of the input code. We use a
fixed number of payloads larger than the target rate of a column. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.CapacityLift

variable {A J V I R : Type} {d : ℕ} {G : SimpleGraph V} {t : ℝ}

def Approaches (G : SimpleGraph V) (label : V → A) (d : ℕ) (t : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < t →
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty J)
      (w : I → J → V) (P : Plan A J d),
      IsCode G w ∧ Local G label w P ∧ b ^ Fintype.card J < Fintype.card I

def Exceeds (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty J)
      (w : I → J → V), IsCode G w ∧ t ^ Fintype.card J < Fintype.card I

theorem margin (ht : 0 < t) (r : ℕ) (hr : 0 < r) :
    ∃ l : ℕ, 0 < l ∧ ∃ b : ℝ, 0 < b ∧ b < t ∧
      t ^ ((l+1)*r) = (l+1 : ℝ) * b ^ (r*l) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (t^r)
  have pl : 0 < l := by exact_mod_cast (pow_pos ht r).trans hl
  have hp : 0 < r*l := Nat.mul_pos hr pl
  let a := t ^ ((l+1)*r) / (l + 1 : ℝ)
  let b := a ^ ((↑(r*l) : ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have he : b^(r*l) = a := Real.rpow_inv_natCast_pow ha.le hp.ne'
  refine ⟨l,pl,b,Real.rpow_pos_of_pos ha _,?_,?_⟩
  · apply lt_of_pow_lt_pow_left₀ (r*l) ht.le
    rw [he]
    apply (div_lt_iff₀ (by positivity : 0 < (l:ℝ)+1)).mpr
    rw [Nat.add_mul, one_mul, Nat.mul_comm l r, pow_add]
    exact mul_lt_mul_of_pos_left (hl.trans (lt_add_one _)) (pow_pos ht _)
  · rw [he, mul_div_cancel₀ _ (by positivity)]

variable [Fintype I] [Fintype J] [Fintype R]

theorem gain_count (b : ℝ) (hb : 0 < b)
    (l : ℕ) (hl : 0 < l) (hr : 0 < Fintype.card R)
    (he : t ^ ((l+1)*Fintype.card R) = (l+1 : ℝ) * b ^ (Fintype.card R*l))
    (sz : b ^ Fintype.card J < Fintype.card I) :
    t ^ Fintype.card (J × Option (Fin l) × R) <
      Fintype.card ((J → Option (Fin l)) × (Fin l → R → I)) := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  rw [Nat.mul_comm (Fintype.card J), pow_mul, he, mul_pow, ← pow_mul, Nat.mul_comm
    (Fintype.card R*l), pow_mul, ← pow_mul (Fintype.card I : ℝ)]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ sz (by positivity) (Nat.mul_pos hr hl).ne')
    (by positivity)


theorem lift_insert [Nonempty J] [Nonempty R]
    (z : (R → I) → J → R → Letter V) (hz : Tagged G z)
    (b : ℝ) (hb : 0 < b) (l : ℕ) (hl : 0 < l)
    (he : t ^ ((l+1)*Fintype.card R) = (l+1 : ℝ) * b ^ (Fintype.card R*l))
    (sz : b ^ Fintype.card J < Fintype.card I) : Exceeds (M G) t := by
  let B := (J → Option (Fin l)) × (Fin l → R → I)
  let K := J × Option (Fin l) × R
  refine ⟨B,K,inferInstance,inferInstance,inferInstance,send (D := Fin l) z, ?_, ?_⟩
  · exact inserted hz
  · exact gain_count (I := I) (J := J) (R := R) b hb l hl Fintype.card_pos he sz

theorem boost [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] [NeZero d]
    {label : V → A} (ht : 0 < t) (sep : Separates G label)
    (approx : Approaches G label d t) : Exceeds (M G) t := by
  let R := Row V A d
  have hr : 0 < Fintype.card R := Fintype.card_pos
  obtain ⟨l,hl,b,hb,hbt,he⟩ := margin ht _ hr
  obtain ⟨I,J,fI,fJ,nJ,w,P,c,loc,sz⟩ := approx b hb hbt
  obtain ⟨z,hz⟩ := tagged sep c P loc
  exact lift_insert (R := R) (I := I) z hz b hb l hl he sz

end TruthMines.CapacityLift
