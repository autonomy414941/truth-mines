module

public import TruthMines.CollatzNonDescent.Lists
public import TruthMines.CollatzNonDescent.Tilts

/-!
# The two linear bounds on a slice

The first estimate counts a single parity window. For the second,
the tilt of the middle words depends on whether the list bound has
an exponential term. In either case the same pair of linear inequalities
in the two odd counts suffices for the uniform bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Real

variable {r b c a j : ℕ} {S : Finset ℕ}

private theorem lower_count {k n : ℕ} (h : Survives k n) (hn : k ≤ n) (hp : 0 < n) :
    k*log 2 ≤ log 2 + count k n * log 3 := by
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^k)
    (show (2:ℝ)^k ≤ 2*3^count k n by exact_mod_cast slope h hn hp)
  rwa [log_pow,log_mul (by positivity) (by positivity),log_pow] at hh

theorem min_ones {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x*log 2 ≤ log 2+y*log 3) : 0.63092*x - 1 ≤ y := by
  linarith only [h,hy,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le hx,
    mul_le_mul_of_nonneg_left log_three_lt_d9.le hy]

namespace Slice

theorem shorter {m : ℕ} (s : Slice r b c a j S) (hm : m ≤ c) :
    Slice r b m a j S :=
  ⟨s.small,fun x hx ↦ (Nat.add_le_add_left hm _).trans (s.large _ hx),
    fun x hx ↦ (s.alive _ hx).mono (by omega),s.first,s.second⟩

theorem single (s : Slice r b c a j S) (hs : S.Nonempty) :
    log S.card ≤ 1.021652*((r:ℝ)+b) - 0.575364*((a:ℝ)+j) := by
  have hi : Set.InjOn (word (r+b)) S := word_injective.mono fun x hx ↦ s.small _ hx
  rw [← card_image_of_injOn hi]
  refine price_image S (word (r+b)) initial_tilt _ hs ?_
  intro x hx
  rw [← count,s.total hx,Nat.cast_add,Nat.cast_add]

theorem growth (s : Slice r b c a j S) (hs : S.Nonempty) (h : 0 < r+b) :
    0.63092*((r:ℝ)+b) - 1 ≤ (a:ℝ)+j := by
  obtain ⟨x,hx⟩ := hs
  have hl := (Nat.le_add_right ..).trans (s.large _ hx)
  have hh := lower_count ((s.alive _ hx).mono (Nat.le_add_right ..)) hl (h.trans_le hl)
  rw [s.total hx,Nat.cast_add,Nat.cast_add] at hh
  exact min_ones (by positivity) (by positivity) hh

private theorem first_price (s : Slice r b c a j S) (hs : S.Nonempty) :
    log (S.image (word r)).card ≤ 1.021652*r - 0.575364*a := by
  refine price_image S _ initial_tilt _ hs ?_
  intro x hx
  rw [← count,s.first _ hx]

private theorem last_price (s : Slice r b c a j S) (hs : S.Nonempty) (h : 0 < r+b)
    (hc : ((a:ℝ)+j)*log 3 ≤ ((r:ℝ)+c)*log 2) :
    log (S.image (lastWord r b c)).card ≤ 0.954512*c - 0.468378*(0.63092*b - 1) := by
  refine price_image S _ final_tilt _ hs ?_
  intro x hx
  have hl := s.large _ hx
  have hh := lower_count (s.alive _ hx) hl (by omega)
  rw [count_add,s.total hx] at hh
  push_cast at hh
  have ho : 0.63092*b - 1 ≤ (ones (lastWord r b c x) : ℝ) :=
    min_ones (by positivity) (by positivity) (by
      change _ ≤ _ + (count c _ : ℝ) * _
      linarith)
  linarith

private theorem coupled (s : Slice r b c a j S) (hs : S.Nonempty) (h : 0 < r+b)
    (hc : ((a:ℝ)+j)*log 3 ≤ ((r:ℝ)+c)*log 2)
    (hr : Rigid r b c (a+j)) {d w l : ℝ} (t : CoupledTilt d w l) :
    (2+l)*log S.card ≤ 2*(1.021652*r - 0.575364*a) +
      (1+l)*(0.954512*c - 0.468378*(0.63092*b - 1)) + d*b - w*j +
      l*(log (3*((r:ℝ)+1)) + max 0 (r*log 2-j*log 3) + (log 2-1/2)*b) := by
  have hh := comparison S (word r) (middle r b) (lastWord r b c) t _ _ hs s.second
    (s.multiplicity hc) (s.injective hr) (s.paired hr)
  have hl := t.bonus
  refine hh.trans ?_
  have h₁ := s.first_price hs
  have h₂ := s.last_price hs h hc
  gcongr
  · convert h₁ using 1; congr 3; ext; simp
  · convert h₂ using 1; congr 3; ext; simp

/-- On each slice, both the exponential sum bound and its linear
competitor apply. The conclusion is in nats per step. -/
theorem estimate (s : Slice r b c a j S) (hs : S.Nonempty)
    (hsize : 100000 ≤ r+b) (hratio : 1000*r = 507*(r+b))
    (hlog : log (3*((r:ℝ)+1)) ≤ 0.00002*((r:ℝ)+b))
    (hc : ((a:ℝ)+j)*log 3 ≤ ((r:ℝ)+c)*log 2)
    (hu : (c:ℝ) ≤ 1.58497*((a:ℝ)+j) - r + 0.00003*((r:ℝ)+b) + 1)
    (hr : Rigid r b c (a+j)) :
    log S.card ≤ 0.6536*((r:ℝ)+b) := by
  have h₀ : (100000:ℝ) ≤ (r:ℝ)+b := by exact_mod_cast hsize
  have h₁ : (1000:ℝ)*r = 507*((r:ℝ)+b) := by exact_mod_cast hratio
  have hp : 0 < r+b := by omega
  obtain ⟨x,hx⟩ := hs
  have hx' := s.large _ hx
  have ha := lower_count ((s.alive _ hx).mono (show r ≤ r+b+c by omega)) (by omega) (by omega)
  rw [s.first _ hx] at ha
  have h₂ := min_ones (by positivity) (by positivity) ha
  have h₃ := s.single ⟨x,hx⟩
  have h₄ : (log 2-1/2)*b ≤ 0.193148*(b:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [log_two_lt_d9]) (by positivity)
  rcases le_total (r*log 2-j*log 3) 0 with h|h
  · have hh := s.coupled ⟨x,hx⟩ hp hc hr short_list_tilt
    rw [max_eq_left h] at hh
    linarith only [h₀,h₁,h₂,h₃,h₄,hu,hlog,hh]
  · have hh := s.coupled ⟨x,hx⟩ hp hc hr long_list_tilt
    rw [max_eq_right h] at hh
    have hu₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) r)
    have hl₃ := mul_le_mul_of_nonneg_left log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
    linarith only [h₀,h₁,h₂,h₃,h₄,hu,hlog,hh,hu₂,hl₃,
      Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) r]

end Slice

end TruthMines.CollatzNonDescent
