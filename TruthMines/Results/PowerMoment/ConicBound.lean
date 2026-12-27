module

public import TruthMines.Results.PowerMoment.Separation

/-! # Counting primitive points on a diagonal conic -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def cost (B U n : ℕ) := 2 * (2:ℝ) ^ #n.primeFactors *
  (2 * (√(U:ℝ) * B) * rate n + 1)

theorem conic_bound {B U a b c : ℕ} (hB : 0 < B)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : c ≤ U) {s : Finset Triple}
    (hs : ∀ x ∈ s, On B a b c x) : (#s : ℝ) ≤ cost B U (a*b*c) := by
  let n := a*b*c
  have hn : 0 < n := by unfold n; positivity
  have hU := hc.trans_le hu
  let H := √(U:ℝ) * B
  have hh : 0 < H := by unfold H; positivity
  let d := 2 * H * rate n
  have hd : 0 < d := mul_pos (by positivity) (rate_pos hn)
  obtain ⟨f,hf⟩ := colors a b c
  let t := (univ : Finset (Color n)) ×ˢ range (⌊d⌋₊+1)
  let F (x : Triple) := (f x, ⌊d*arc a b c x⌋₊)
  have he (x) (hx : x ∈ s) := arc_bounds ha hb hc (hs x hx).box (hs x hx).eq
  have mt (x) (hx : x ∈ s) : F x ∈ t :=
    mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (mul_le_of_le_one_right hd.le (he x hx).2)))⟩
  have hq : #s ≤ 2 * #t := by
    refine card_le_mul_card_image_of_maps_to mt 2 ?_
    intro r _
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,e,g,i⟩ := two_lt_card.mp h
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (ex.trans ey.symm)
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj (ex.trans ez.symm)
    have hv := volume_lower ha hb hc (hs _ hx) (hs _ hy) (hs _ hz) e g i
      (hf x y z (hs x hx).eq (hs y hy).eq (hs z hz).eq h₁ h₃)
    have pos (x) (hx : x ∈ s) := (leg_pos hc ((hs x hx).box 2).1).le
    have le (x) (hx : x ∈ s) := leg_le hu (hs x hx).box
    exact spacing hn hh hv (pos x hx) (pos y hy) (pos z hz) (le x hx) (le y hy)
      (le z hz) rfl h₂ h₄ (he x hx).1.le (he y hy).1.le (he z hz).1.le
  have hu' := color_count n
  simp only [t,card_product,card_univ,card_range] at hq
  have h₀ : (#s:ℝ) ≤ 2 * ((2:ℝ)^#n.primeFactors * ((⌊d⌋₊:ℝ)+1)) := by
    exact_mod_cast hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu'))
  rw [← mul_assoc] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le hd.le) _) (by positivity))

end PowerMoment
