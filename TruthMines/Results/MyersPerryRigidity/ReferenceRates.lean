module
public import TruthMines.Results.MyersPerryRigidity.ReferenceLie
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Along W the two direction pairs and their tangent variations
rotate at the same instantaneous speeds. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
namespace Ref

variable {x X : E} (a b : ℝ)

theorem rate_r (hx : 0 < r x) (X : E) :
    HasDerivAt (fun t => r (line x X t)) (n x ⬝ᵥ X) 0 := by
  have h := along_line _ X (diff hx smooth_r)
  rw [directional] at h
  simp only [D_r hx] at h
  rw [dotProduct_comm]
  exact h

theorem rate_n (hx : 0 < r x) (X : E) (i : I) (hi : i ≠ 0) :
    HasDerivAt (fun t => n (line x X t) i) (dn x i ⬝ᵥ X) 0 := by
  have hn := (line_component x X i).div (rate_r hx X) (by rw [line_zero]; exact hx.ne')
  simp only [line_zero] at hn
  rw [show (X i*r x - x i*(n x ⬝ᵥ X))/r x^2 = dn x i ⬝ᵥ X by
    rw [dn_apply,component hx i hi]; field_simp] at hn
  simp only [n,ite_eq_right hi]
  exact hn

theorem Z_components (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    Z a b x X 0 = 0 ∧
    Z a b x X 1 = Delta a b x * (dn x 1 ⬝ᵥ X) - speed a b (r x)*X 2 ∧
    Z a b x X 2 = Delta a b x * (dn x 2 ⬝ᵥ X) + speed a b (r x)*X 1 ∧
    Z a b x X 3 = Delta a b x * (dn x 3 ⬝ᵥ X) - speed b a (r x)*X 4 ∧
    Z a b x X 4 = Delta a b x * (dn x 4 ⬝ᵥ X) + speed b a (r x)*X 3 := by
  have hw (i) : HasDerivAt (fun t => W a b (line x X t) i) (Z a b x X i) 0 :=
    along_line _ X (diff hx (smooth_W a b i))
  have hd := (rate_r hx X).pow 2
  simp only [ht,mul_zero] at hd
  have hΔ : HasDerivAt (fun t => Delta a b (line x X t)) 0 0 := by
    have H := ((hd.add_const (a^2)).mul (hd.add_const (b^2))).sub (hd.const_mul (mass a b))
    simp only [zero_mul,mul_zero,add_zero,sub_zero] at H
    exact H
  have hs (u v) : HasDerivAt (fun t => speed u v (r (line x X t))) 0 0 := by
    have H := (hd.add_const (v^2)).const_mul u
    rw [mul_zero] at H
    exact H
  have hz := hd.const_mul (mass a b)
  rw [mul_zero] at hz
  have h₁ := (hΔ.mul (rate_n hx X 1 (by decide))).sub ((hs a b).mul (line_component x X 2))
  have h₂ := (hΔ.mul (rate_n hx X 2 (by decide))).add ((hs a b).mul (line_component x X 1))
  have h₃ := (hΔ.mul (rate_n hx X 3 (by decide))).sub ((hs b a).mul (line_component x X 4))
  have h₄ := (hΔ.mul (rate_n hx X 4 (by decide))).add ((hs b a).mul (line_component x X 3))
  simp only [line_zero, zero_mul,zero_add] at h₁ h₂ h₃ h₄
  exact ⟨(hw 0).unique hz,(hw 1).unique h₁,(hw 2).unique h₂,(hw 3).unique h₃,(hw 4).unique h₄⟩

def moving (x : E) (t : ℝ) := line x (W a b x) t
def lifted (x X : E) (t : ℝ) := line X (Z a b x X) t

@[simp] theorem moving_zero (x : E) : moving a b x 0 = x := line_zero _ _
@[simp] theorem lifted_zero (x X : E) : lifted a b x X 0 = X := line_zero _ _

theorem moving_r (hx : 0 < r x) :
    HasDerivAt (fun t => r (moving a b x t)) (Delta a b x) 0 :=
  (dr_W a b hx) ▸ rate_r hx (W a b x)

theorem moving_dr (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    HasDerivAt (fun t => n (moving a b x t) ⬝ᵥ lifted a b x X t) 0 0 := by
  have hn (i : I) (hi : i ≠ 0) := (rate_n hx (W a b x) i hi).mul (line_component X (Z a b x X) i)
  have h := (((hn 1 (by decide)).add (hn 2 (by decide))).add (hn 3 (by decide))).add
    (hn 4 (by decide))
  simp only [line_zero] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dn_W a b hx
  obtain ⟨_,z₁,z₂,z₃,z₄⟩ := Z_components a b hx ht
  rw [h₁,h₂,h₃,h₄,z₁,z₂,z₃,z₄] at h
  simp only [dn_apply,ht,mul_zero,sub_zero] at h
  simp only [dotProduct,Fin.sum_univ_five,n_time, zero_mul,zero_add] at ht ⊢
  convert h using 1 <;> try rfl
  linear_combination -(Delta a b x / r x) * ht

theorem moving_dv (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    HasDerivAt (fun t => dv (moving a b x t) ⬝ᵥ lifted a b x X t) 0 0 := by
  have h := (line_component X (Z a b x X) 0).add (moving_dr a b hx ht)
  rw [(Z_components a b hx ht).1,add_zero] at h
  simp only [dv_apply]
  exact h

theorem moving_dn (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0)
    (i : I) (hi : i ≠ 0) (d : ℝ)
    (hz : Z a b x X i = Delta a b x * (dn x i ⬝ᵥ X) + d) :
    HasDerivAt (fun t => dn (moving a b x t) i ⬝ᵥ lifted a b x X t) (d / r x) 0 := by
  have hn : HasDerivAt (fun t => n (moving a b x t) i) (dn x i ⬝ᵥ W a b x) 0 :=
    rate_n hx _ _ hi
  have hv : HasDerivAt (fun t => lifted a b x X t i) (Z a b x X i) 0 := line_component _ _ _
  have h := (hv.fun_sub (hn.fun_mul (moving_dr a b hx ht))).fun_div (moving_r a b hx)
    (by rw [moving_zero]; exact hx.ne')
  simp only [moving_zero,lifted_zero,ht,mul_zero,add_zero,sub_zero,hz,dn_apply] at h
  simp only [dn_apply]
  convert h using 1
  field_simp
  ring

/-- One common instantaneous rotation of two coordinate pairs. -/
def Turns (c : ℝ) (u v : ℝ → ℝ) : Prop :=
  HasDerivAt u (-c * v 0) 0 ∧ HasDerivAt v (c * u 0) 0

theorem Turns.norm {c : ℝ} {u v : ℝ → ℝ} (h : Turns c u v) :
    HasDerivAt (fun t => u t ^ 2 + v t ^ 2) 0 0 := by
  convert (h.1.pow 2).add (h.2.pow 2) using 1
  norm_num
  ring

theorem Turns.area {c : ℝ} {u v p q : ℝ → ℝ} (h : Turns c u v) (k : Turns c p q) :
    HasDerivAt (fun t => u t * q t - v t * p t) 0 0 := by
  convert (h.1.fun_mul k.2).fun_sub (h.2.fun_mul k.1) using 1
  ring

def axis (x : E) (i : I) (t : ℝ) := n (moving a b x t) i
def screen (x X : E) (i : I) (t : ℝ) := dn (moving a b x t) i ⬝ᵥ lifted a b x X t

theorem axis_turn (hx : 0 < r x) :
    Turns (speed a b (r x)) (axis a b x 1) (axis a b x 2) ∧
    Turns (speed b a (r x)) (axis a b x 3) (axis a b x 4) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dn_W a b hx
  simp only [Turns,axis,moving_zero,← h₁,← h₂,← h₃,← h₄]
  exact ⟨⟨rate_n hx _ _ (by decide),rate_n hx _ _ (by decide)⟩,
    ⟨rate_n hx _ _ (by decide),rate_n hx _ _ (by decide)⟩⟩

theorem screen_turn (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    Turns (speed a b (r x)) (screen a b x X 1) (screen a b x X 2) ∧
    Turns (speed b a (r x)) (screen a b x X 3) (screen a b x X 4) := by
  obtain ⟨_,z₁,z₂,z₃,z₄⟩ := Z_components a b hx ht
  have h₁ := moving_dn a b hx ht 1 (by decide) (-speed a b (r x)*X 2) (by rw [z₁]; ring)
  have h₂ := moving_dn a b hx ht 2 (by decide) _ z₂
  have h₃ := moving_dn a b hx ht 3 (by decide) (-speed b a (r x)*X 4) (by rw [z₃]; ring)
  have h₄ := moving_dn a b hx ht 4 (by decide) _ z₄
  have he (i : I) : screen a b x X i 0 = X i / r x := by simp [screen,dn_apply,ht]
  unfold Turns
  simp only [he,← mul_div_assoc]
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

theorem moving_spin (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    HasDerivAt (fun t => spin a b (moving a b x t) ⬝ᵥ lifted a b x X t) 0 0 := by
  obtain ⟨h₁,h₂⟩ := axis_turn a b hx
  obtain ⟨h₃,h₄⟩ := screen_turn a b hx ht
  have h := ((h₁.area h₃).const_mul a).add ((h₂.area h₄).const_mul b)
  simp only [mul_zero,add_zero] at h
  simp only [spin_apply]
  exact h

theorem moving_omega (hx : 0 < r x) :
    HasDerivAt (fun t => omega a b (moving a b x t)) (2*r x*Delta a b x) 0 := by
  obtain ⟨h₁,h₂⟩ := axis_turn a b hx
  have h := (((moving_r a b hx).pow 2).add (h₂.norm.const_mul (a^2))).add (h₁.norm.const_mul (b^2))
  norm_num [moving_zero] at h
  exact h

end Ref

end TruthMines.Results.MyersPerryRigidity
