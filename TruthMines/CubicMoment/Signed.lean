import TruthMines.CubicMoment.Six

/-! # Splitting off signs and zero coordinates -/

open Finset Filter Real
open scoped Classical
noncomputable section
namespace CubicMoment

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

lemma sign_cube (x : ℤ) :
    x^3 = factor (sign x) * (mag x:ℤ)^3 + correction (sign x) := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [sign,mag,hx,hx.ne,factor,correction,abs_of_neg hx]
    ring
  · subst x
    simp [sign,mag,factor,correction]
  · simp [sign,mag,hx.not_gt,hx.ne',factor,correction,abs_of_pos hx]

abbrev Signs := Fin 6 → J

def signs (x : Coeffs) : Signs := sign ∘ x

def positive (x : Coeffs) : Six := mag ∘ x

def Equation (B : ℕ) (c : Coeffs) (r : ℤ) (x : Coeffs) :=
  (∀ i, (x i).natAbs ≤ B) ∧ (∑ i, c i * (x i)^3) = r

variable {B : ℕ} {c : Coeffs} {r : ℤ} {s : Finset Coeffs}

lemma sign_count (hb : 0 < B) (hc : ∀ i, c i ≠ 0) (h : ∀ x ∈ s, Equation B c r x)
    (e : Signs) : (#{x ∈ s | signs x = e} : ℝ) ≤ energy cubes (triples B) := by
  let t := s.filter fun x => signs x = e
  have he (x) (hx : x ∈ t) : signs x = e := (mem_filter.mp hx).2
  have hi : Set.InjOn positive (↑t) := by
    intro x hx y hy hxy
    exact funext fun i => mag_inj (congrFun ((he _ hx).trans (he _ hy).symm) i)
      (congrFun hxy i)
  let a := fun i => c i * factor (e i)
  have ha (i) : a i ≠ 0 := mul_ne_zero (hc i) (by unfold factor; split <;> decide)
  rw [← card_image_iff.mpr hi]
  apply positive_six B ha (r - ∑ i, c i * correction (e i))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,hh⟩ := h x (mem_filter.mp hx).1
  refine ⟨fun i => mag_bound hb (hm i),?_⟩
  rw [eq_sub_iff_add_eq,← sum_add_distrib,← hh,← he x hx]
  refine sum_congr rfl fun i _ => ?_
  unfold a
  rw [← he x hx,sign_cube (x i)]
  simp only [signs,positive,Function.comp_apply]
  ring

end CubicMoment
