module

public import TruthMines.Results.SubWeyl.Window
public import Mathlib.Analysis.PSeries

/-!
# Summable tails on a very eccentric dual lattice

A uniform majorant for every finite subsum is enough. The independent
coordinate bounds are combined *before* the annular count.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Finset Topology

def mass : ℝ := ∑' i : ℕ, ((i : ℝ)^2)⁻¹

theorem mass_nonneg : 0 ≤ mass := tsum_nonneg fun i => by positivity

def decay (x : ℝ) := (1+|x|)^4
theorem decay_pos (x : ℝ) : 0 < decay x := by unfold decay; positivity

def Rapid (f : ℝ → ℂ) (a : ℝ) : Prop := ∀ x, ‖f x‖ * decay x ≤ a

theorem Rapid.nonneg {f : ℝ → ℂ} {a : ℝ} (h : Rapid f a) : 0 ≤ a :=
  (mul_nonneg (norm_nonneg _) (decay_pos 0).le).trans (h _)

private def shell (A : Angle) (B : Frame) (z : Points) :=
  ⌊max |B.x A z| |B.y A z|⌋₊ + 1

private theorem shell_est (A : Angle) (B : Frame) (z : Points) :
    1 ≤ (shell A B z : ℝ) ∧ z ∈ B.box A (shell A B z) (shell A B z) ∧
      (shell A B z : ℝ)^4 ≤ decay (B.x A z) * decay (B.y A z) := by
  let x := |B.x A z|
  let y := |B.y A z|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hs : (shell A B z : ℝ) = (⌊max x y⌋₊ : ℝ)+1 := by simp [shell,x,y]
  have ht : max x y < (shell A B z : ℝ) := by rw [hs]; exact Nat.lt_floor_add_one _
  refine ⟨by rw [hs]; simp, ⟨(le_max_left x y).trans ht.le,(le_max_right x y).trans ht.le⟩,?_⟩
  unfold decay
  rw [← mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  rw [hs]
  have hd := Nat.floor_le (show 0 ≤ max x y by positivity)
  change _ ≤ (1+x)*(1+y)
  rcases max_choice x y with h|h <;> rw [h] at hd ⊢ <;> nlinarith

private theorem partial_norm {A : Angle} {B : Frame} (hb : 0 < B.vol)
    {W : Points → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖W z‖ * (decay (B.x A z)*decay (B.y A z)) ≤ C) (S : Finset Points) :
    ∑ z ∈ S, ‖W z‖ ≤ (4*B.vol+2) * C * mass := by
  let I := S.image (shell A B)
  have he : ∀ i ∈ I, ∑ z ∈ S with shell A B z = i, ‖W z‖ ≤
      (4*B.vol+2) * C * ((i : ℝ)^2)⁻¹ := by
    intro i hi
    obtain ⟨u,_,hu⟩ := mem_image.mp hi
    have hi' : 1 ≤ (i : ℝ) := hu ▸ (shell_est A B u).1
    have hip : 0 < (i : ℝ) := zero_lt_one.trans_le hi'
    let T := S.filter fun z => shell A B z = i
    have hm : ∀ z ∈ T, z ∈ B.box A (i : ℝ) (i : ℝ) ∧ ‖W z‖ ≤ C / (i : ℝ)^4 := by
      intro z hz
      rw [← (mem_filter.mp hz).2]
      have hh := (shell_est A B z).2
      refine ⟨hh.1,(le_div_iff₀ (by have := (shell_est A B z).1; positivity)).mpr ?_⟩
      exact (mul_le_mul_of_nonneg_left hh.2 (norm_nonneg _)).trans (h z)
    have hk := Frame.count hb hip.le hip.le (A := A) (U := T) fun z hz => (hm z hz).1
    have hk' : (T.card : ℝ) ≤ (4*B.vol+2)*(i : ℝ)^2 :=
      hk.trans (by nlinarith [show (1 : ℝ) ≤ (i : ℝ)^2 by nlinarith])
    refine (sum_le_sum (s := T) fun z hz => (hm z hz).2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ C/(i : ℝ)^4)).trans_eq
      (by field_simp)
  rw [← sum_fiberwise_of_maps_to (t := I) (g := shell A B) (fun _ hz => mem_image_of_mem _ hz)]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum I
      (fun i _ => by positivity)) (by positivity)

theorem absolute {A : Angle} {B : Frame} (hb : 0 < B.vol)
    {W : Points → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖W z‖ * (decay (B.x A z)*decay (B.y A z)) ≤ C) :
    Summable W ∧ ‖∑' z, W z‖ ≤ (4*B.vol+2) * C * mass := by
  have hn : (0 : Points → ℝ) ≤ fun z => ‖W z‖ := fun _ => norm_nonneg _
  have hs := summable_of_sum_le hn (partial_norm hb hc h)
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans
    (Real.tsum_le_of_sum_le hn (partial_norm hb hc h))⟩

theorem rapid_product (A : Angle) {B : Frame} (hb : 0 < B.vol)
    {f g : ℝ → ℂ} {r s : ℝ} (hf : Rapid f r) (hg : Rapid g s) :
    Summable (weight A B f g) ∧ ‖∑' z, weight A B f g z‖ ≤ (4*B.vol+2)*(r*s)*mass := by
  refine absolute (A := A) hb (mul_nonneg hf.nonneg hg.nonneg) ?_
  intro z
  rw [weight,norm_mul,mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _)
    (mul_nonneg (norm_nonneg _) (decay_pos _).le) hf.nonneg

end TruthMines.Results.SubWeyl
