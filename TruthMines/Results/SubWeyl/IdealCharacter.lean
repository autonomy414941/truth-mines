module

public import TruthMines.Results.SubWeyl.Fundamental

/-!
# The unramified angular character on integral ideals

The chosen generator is used only in the construction. The character
formula on principal ideals holds for every nonzero generator.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

attribute [local instance] domain

def angle (j : ℤ) (z : R) :=
  absPower (beta u₀ j) (x₁ z) * absPower (-beta u₀ j) (x₂ z)

theorem angle_mul (j : ℤ) {z w : R} (hz : z ≠ 0) (hw : w ≠ 0) :
    angle j (z*w) = angle j z*angle j w := by
  simp only [angle,x₁_mul,x₂_mul,absPower_mul _ (x₁_ne hz) (x₁_ne hw),
    absPower_mul _ (x₂_ne hz) (x₂_ne hw)]
  ring

theorem angle_neg (j : ℤ) (z : R) : angle j (-z) = angle j z := by
  have hn : x₁ (-z) = -x₁ z := map_neg eval _
  have hn' : x₂ (-z) = -x₂ z := by rw [← x₁_star,star_neg,← eval_apply,map_neg,eval_apply,x₁_star]
  simp only [angle,absPower,hn,hn',abs_neg]

theorem absPower_zpow (ρ : ℂ) (x : ℝ) (n : ℤ) :
    absPower ρ (x^n) = (absPower ρ x)^n := by
  simp only [absPower,Real.log_abs,Real.log_zpow,Complex.ofReal_mul,Complex.ofReal_intCast,
    mul_left_comm ρ (n:ℂ),Complex.exp_int_mul]

theorem angle_unit (j n : ℤ) : angle j (fundamental^n).val = 1 := by
  have hp := zpow_pos unit_pos n
  have hm := unit_norm (fundamental^n)
  rw [fundamental_zpow,abs_of_pos hp] at hm
  have he : |x₂ (fundamental^n).val| = |(u₀^n)⁻¹| := by
    rw [abs_of_pos (inv_pos.mpr hp)]
    exact (inv_eq_of_mul_eq_one_right hm).symm
  rw [angle,fundamental_zpow,absPower_congr _ he,absPower_inv,absPower_zpow,absPower_zpow,
    show absPower (-beta u₀ j) u₀ = (absPower (beta u₀ j) u₀)⁻¹ by
      rw [absPower,neg_mul,Complex.exp_neg,absPower],inv_zpow,inv_inv,← mul_zpow,
    ← split_power,← two_mul,period unit_gt,one_zpow]

open scoped Classical in
def idealValue (I : Ideal R) :=
  if h : I ≠ ⊥ then angle 1 (gen ⟨I,h⟩) else (0:ℂ)

theorem val_gen (I : NonzeroIdeal) : idealValue I.val = angle 1 (gen I) := by
  rw [idealValue,dite_eq_left I.property]

theorem val_span {z : R} (hz : z ≠ 0) : idealValue (Ideal.span {z}) = angle 1 z := by
  let I : NonzeroIdeal := ⟨Ideal.span {z},fun h => hz (Ideal.span_singleton_eq_bot.mp h)⟩
  obtain ⟨w,hw,hp⟩ := signed_inside hz
  have hn : w ≠ 0 := by
    rintro rfl
    simp [x₁] at hp
  obtain ⟨n,hi⟩ := shift_inside w hp
  have he : Ideal.span {gen I} = Ideal.span {w*(fundamental^n).val} := by
    rw [gen_span,Ideal.span_singleton_mul_right_unit (fundamental^n).isUnit]
    change Ideal.span {z} = _
    rcases hw with rfl|rfl
    · rfl
    · exact (Ideal.span_singleton_neg _).symm
  change idealValue I.val = _
  rw [val_gen,unique_inside (gen_inside I) hi he,angle_mul _ hn (fundamental^n).ne_zero,
    angle_unit, mul_one]
  rcases hw with rfl|rfl
  · rfl
  · exact angle_neg _ _

theorem val_bot : idealValue ⊥ = 0 := by simp [idealValue]

def psi : Ideal R →*₀ ℂ where
  toFun := idealValue
  map_zero' := val_bot
  map_one' := by
    rw [Ideal.one_eq_top,← Ideal.span_singleton_one,val_span one_ne_zero]
    have h₁ : x₁ 1 = 1 := map_one eval
    have h₂ : x₂ 1 = 1 := by rw [← x₁_star,star_one,h₁]
    simp [angle,h₁,h₂,absPower]
  map_mul' I J := by
    obtain ⟨z,rfl⟩ := principal I
    obtain ⟨w,rfl⟩ := principal J
    rw [Ideal.span_singleton_mul_span_singleton]
    by_cases hz : z = 0
    · simp [hz,val_bot]
    by_cases hw : w = 0
    · simp [hw,val_bot]
    rw [val_span (mul_ne_zero hz hw),val_span hz,val_span hw,angle_mul _ hz hw]

theorem psi_span {z : R} (hz : z ≠ 0) : psi (Ideal.span {z}) = angle 1 z :=
  val_span hz

theorem psi_norm (I : Ideal R) (h : I ≠ ⊥) : ‖psi I‖ = 1 := by
  let J : NonzeroIdeal := ⟨I,h⟩
  have hn := (gen_inside J).ne
  change ‖idealValue J.val‖ = 1
  simp [val_gen,angle,norm_absPower _ (x₁_ne hn),norm_absPower _ (x₂_ne hn)]

theorem angle_zpow (j : ℤ) (z : R) : (angle 1 z)^j = angle j z := by
  have hb : beta u₀ j = (j:ℂ)*beta u₀ 1 := by
    unfold beta angleFreq
    push_cast
    ring
  simp only [angle,mul_zpow,absPower,hb,← Complex.exp_int_mul]
  congr 2
  · ring
  · ring

theorem psi_pow {z : R} (hz : z ≠ 0) (j : ℤ) :
    psi (Ideal.span {z})^j = angle j z := by rw [psi_span hz,angle_zpow]

end TruthMines.Results.SubWeyl.DiscEight
