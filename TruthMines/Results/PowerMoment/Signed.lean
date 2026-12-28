module

public import TruthMines.Results.PowerMoment.Six

/-! # Splitting off signs and zero coordinates -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

def sign (x : ℤ) : J := if x < 0 then 1 else if x = 0 then 2 else 0
def mag (x : ℤ) := if x = 0 then 1 else x.natAbs
def factor (t : J) : ℤ := if t = 1 then -1 else 1
def correction (t : J) : ℤ := if t = 2 then -1 else 0

lemma mag_bound {x : ℤ} {B : ℕ} (hB : 0 < B) (h : x.natAbs ≤ B) :
    0 < mag x ∧ mag x ≤ B := by
  unfold mag
  split
  · exact ⟨zero_lt_one,hB⟩
  next he => exact ⟨Int.natAbs_pos.mpr he,h⟩

lemma mag_inj {x y : ℤ} (hs : sign x = sign y) (h : mag x = mag y) : x = y := by
  unfold mag at h
  unfold sign at hs
  split_ifs at hs h <;> first | exact absurd hs (by decide) | omega

lemma sign_power {ℓ : ℕ} (hℓ : 0 < ℓ) (x : ℤ) :
    x^ℓ = factor (sign x)^ℓ * (mag x:ℤ)^ℓ + correction (sign x) := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [sign,mag,hx,hx.ne,factor,correction,abs_of_neg hx,← mul_pow]
  · subst x
    simp [sign,mag,factor,correction,zero_pow hℓ.ne']
  · simp [sign,mag,hx.not_gt,hx.ne',factor,correction,abs_of_pos hx]

abbrev Signs := Fin 6 → J

def signs (x : Coeffs) : Signs := sign ∘ x

def positive (x : Coeffs) : Six := mag ∘ x

def Equation (ℓ B : ℕ) (c : Coeffs) (r : ℤ) (x : Coeffs) :=
  (∀ i, (x i).natAbs ≤ B) ∧ (∑ i, c i * (x i)^ℓ) = r

variable {B : ℕ} {c : Coeffs} {r : ℤ} {s : Finset Coeffs}

lemma sign_count {ℓ : ℕ} (hℓ : 0 < ℓ) (hb : 0 < B) (hc : ∀ i, c i ≠ 0) (h : ∀ x ∈ s, Equation ℓ B c r x)
    (e : Signs) : (#{x ∈ s | signs x = e} : ℝ) ≤ energy (sumPow ℓ) (triples B) := by
  let t := s.filter fun x => signs x = e
  have he (x) (hx : x ∈ t) : signs x = e := (mem_filter.mp hx).2
  have hi : Set.InjOn positive (↑t) := by
    intro x hx y hy hxy
    exact funext fun i => mag_inj (congrFun ((he _ hx).trans (he _ hy).symm) i)
      (congrFun hxy i)
  let a := fun i => c i * factor (e i)^ℓ
  have ha (i) : a i ≠ 0 := mul_ne_zero (hc i) (pow_ne_zero _ (by unfold factor; split <;> decide))
  rw [← card_image_iff.mpr hi]
  apply positive_six ℓ B ha (r - ∑ i, c i * correction (e i))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,hh⟩ := h x (mem_filter.mp hx).1
  refine ⟨fun i => mag_bound hb (hm i),?_⟩
  rw [eq_sub_iff_add_eq,← sum_add_distrib,← hh,← he x hx]
  refine sum_congr rfl fun i _ => ?_
  unfold a
  rw [← he x hx,sign_power hℓ (x i)]
  simp only [signs,positive,Function.comp_apply]
  ring

end PowerMoment
