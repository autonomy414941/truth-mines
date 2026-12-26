module

public import TruthMines.Results.MahlerCount.Size
public import TruthMines.Results.MahlerCount.Scales

/-!
# Uniform estimates on the available scales
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


structure Window (d N J : ℕ) (T : ℝ) : Prop where
  height : 1 ≤ T
  levels : 0 < J
  base : 10 ≤ N
  room : N^(9*2^J) ≤ d
  separation : 4*T^3 < N
  sampling : 36 * Real.log d ≤ N

variable {d N J S t : ℕ} {T : ℝ}

theorem Window.pos (h : Window d N J T) : 0 < N := by have := h.base; omega
theorem Window.le (h : Window d N J T) : N ≤ d :=
  (Nat.le_self_pow (by positivity : 9*2^J ≠ 0) _).trans h.room
theorem Window.ten (h : Window d N J T) : 10 ≤ d := h.base.trans h.le

private theorem accurate_of_ge (hd : 10 ≤ d) (hs : S ≤ d)
    (hx : 36*Real.log d ≤ S) (hp : 0 < S) : Accurate d S := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs0 : 0 < (S:ℝ) := by positivity
  have hc : (2/3:ℝ) ≤ Real.exp (-(1:ℝ)/3) := by linarith [Real.add_one_le_exp (-(1:ℝ)/3)]
  have he : (d:ℝ)^12 * (2/3:ℝ)^S ≤ 1 := by
    calc
      _ ≤ Real.exp (Real.log d)^12 * Real.exp (-(1:ℝ)/3)^S := by
        rw [Real.exp_log hd0]
        gcongr
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
        push_cast
        linarith
  apply (le_div_iff₀ (pow_pos hs0 10)).mpr
  rw [mul_right_comm _ ((2/3:ℝ)^S)]
  apply le_trans _ he
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  calc
    _ ≤ (d:ℝ)*d*d^10 := by gcongr
    _ = _ := by ring

theorem Window.fine (h : Window d N J T) {j : ℕ} (hj : j < J) :
    Fine d (scale N j) T := by
  have h1 := h.base.trans (scale_lower N j)
  have h2 := scale_upper h.pos h.room hj
  have hl : (N:ℝ) ≤ scale N j := by exact_mod_cast scale_lower N j
  exact ⟨h1, h2, h.height, h.separation.trans_le hl,
    accurate_of_ge h.ten ((Nat.le_self_pow (by decide : 9 ≠ 0) _).trans h2)
      (h.sampling.trans hl) (h.pos.trans_le (scale_lower ..))⟩

def Cheap (d N J S t : ℕ) (T : ℝ) : Prop :=
  N ≤ S ∧ Fine d S T ∧ (t:ℝ)*Real.log S ≤ 2*d*Real.log T/J

theorem exists_class (h : Window d N J T) {p : Polynomial ℤ}
    (hp : p.natDegree = d) (ht : (overC p).mahlerMeasure ≤ T) :
    ∃ S ≤ d, ∃ t ≤ d, Cheap d N J S t T ∧ classAt d S t T p := by
  have hne : p ≠ 0 := by
    rintro rfl
    simp at hp
    have := h.pos.trans_le h.le
    omega
  obtain ⟨P, _⟩ := root_data_with_roots hne hp ht
  obtain ⟨j,hj,hc⟩ := economy h.pos h.levels P.budget
  have hr : (large P.z (scale N j)).card ≤ d := by
    exact (card_le_univ _).trans (Fintype.card_fin _).le
  exact ⟨_, (h.fine hj).le, _, hr, ⟨scale_lower .., h.fine hj, hc⟩, P, le_rfl⟩

def overhead (d N : ℕ) : ℝ := ((d:ℝ)/N) * (1+Real.log d)
def mainCost (d J : ℕ) (T : ℝ) : ℝ := 176*d*Real.log T/J

theorem Window.overhead_bounds (h : Window d N J T) :
    1 ≤ (d:ℝ)/N ∧ 0 ≤ Real.log d ∧
    Real.log d ≤ overhead d N ∧ (d:ℝ)/N ≤ overhead d N := by
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have h1 : (1:ℝ) ≤ (d:ℝ)/N := (one_le_div hn).mpr (by exact_mod_cast h.le)
  have h2 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast h.pos.trans_le h.le)
  unfold overhead
  exact ⟨h1, h2, by nlinarith, by nlinarith⟩

theorem class_cost (h : Window d N J T) (hc : Cheap d N J S t T) :
    ((descriptions d S t).card:ℝ) ≤
      Real.exp (mainCost d J T + 2200*overhead d N) := by
  obtain ⟨hns,hf,hcost⟩ := hc
  apply (description_bound h.ten hf.pos t).trans
  rw [Real.exp_le_exp]
  obtain ⟨h1,h2,h3,h4⟩ := h.overhead_bounds
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hs : (0:ℝ) < S := by exact_mod_cast hf.pos
  have hls : Real.log S ≤ Real.log d := Real.log_le_log hs (by exact_mod_cast hf.le)
  have hh : (d:ℝ)/S ≤ (d:ℝ)/N := by gcongr
  have hslots : (slots d S:ℝ) ≤ 2*((d:ℝ)/N) := by
    have hh' : ((d/S:ℕ):ℝ) ≤ (d:ℝ)/S := by
      rw [le_div_iff₀ hs, mul_comm]
      exact_mod_cast Nat.mul_div_le d S
    unfold slots
    push_cast
    linarith
  have hex : 88*((t:ℝ)*Real.log S) ≤ mainCost d J T := by
    exact (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 88)).trans
      (le_of_eq (by unfold mainCost; ring))
  have hs1 : 162*(d:ℝ)/S ≤ 162*overhead d N := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans h4) (by norm_num)
  have hs2 : (slots d S:ℝ)*Real.log d ≤ 2*overhead d N := by
    apply (mul_le_mul_of_nonneg_right hslots h2).trans
    unfold overhead
    linarith
  linarith

end TruthMines.Results.MahlerCount
