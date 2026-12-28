module

public import TruthMines.Results.SquarefulTriples.SquarefulGrid
public import TruthMines.Results.SquarefulTriples.Sieve

/-!
# Möbius inversion on square divisors of the cubic variable

Dividing y by a square d² scales the height cap by d⁶.
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {t : ℝ} {a : ℕ × ℕ} {d n : ℕ}

lemma grid_limits (ht : 0 ≤ t) (ha : a ∈ grid t) : (root a.2 : ℝ) ≤ t := by
  obtain ⟨hx,hy,hu⟩ := (mem_grid ht).mp ha
  have hh : root a.2 ∣ a.2 := by
    conv_rhs => rw [← split a.2]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hx' : (1:ℝ) ≤ a.1 := by exact_mod_cast hx
  have hy' : (1:ℝ) ≤ a.2 := by exact_mod_cast hy
  calc
    _ ≤ (a.2:ℝ) := by exact_mod_cast Nat.le_of_dvd hy hh
    _ ≤ (a.2:ℝ)^3 := le_self_pow₀ hy' (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx')).trans hu

lemma segment_sieve (hn : 0 < n) (hu : (n:ℝ) ≤ t) :
    (∑ d ∈ segment t, if d ∣ n then (moebius d : ℝ) else 0) = if n = 1 then 1 else 0 := by
  have he : (segment t).filter (· ∣ n) = n.divisors := by
    ext d
    rw [mem_filter,mem_segment,Nat.mem_divisors,and_iff_left hn.ne',and_iff_right_of_imp]
    intro hd
    exact ⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hu⟩
  rw [← sum_filter,he,mobius_indicator]

lemma rescale (hd : 0 < d) {x y : ℕ} :
    (x:ℝ)^2 * (y:ℝ)^3 ≤ t/(d:ℝ)^6 ↔
      (x:ℝ)^2 * ((d^2*y:ℕ):ℝ)^3 ≤ t := by
  rw [le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_pow]
  ring_nf

lemma divided_grid (ht : 0 ≤ t) (hd : 0 < d) :
    #(grid (t/(d:ℝ)^6)) = #((grid t).filter fun a => d ∣ root a.2) := by
  have ht' : 0 ≤ t/(d:ℝ)^6 := by positivity
  refine card_bij (fun a _ => (a.1,d^2*a.2)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hx,hy,hu⟩ := (mem_grid ht').mp ha
    have hp := Nat.mul_pos (pow_pos hd 2) hy
    exact mem_filter.mpr ⟨(mem_grid ht).mpr ⟨hx,hp,(rescale hd).mp hu⟩,
      (divides_root hp hd).mpr (dvd_mul_right _ _)⟩
  · intro a _ b _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) h₂)
  · rintro ⟨x,y⟩ ha
    obtain ⟨hp,hh⟩ := mem_filter.mp ha
    obtain ⟨hx,hy,hu⟩ := (mem_grid ht).mp hp
    obtain ⟨w,rfl⟩ : d^2 ∣ y := (divides_root hy hd).mp hh
    exact ⟨(x,w),(mem_grid ht').mpr ⟨hx,Nat.pos_of_mul_pos_left hy,(rescale hd).mpr hu⟩,rfl⟩

lemma grid_sieve (ht : 0 ≤ t) :
    total (multiple 1) t = ∑ d ∈ segment t, (moebius d:ℝ) * count (t/(d:ℝ)^6) := by
  rw [total,← card_primitive ht,primitive,← sum_boole]
  refine (sum_congr rfl fun a ha =>
    (segment_sieve (root_pos ((mem_grid ht).mp ha).2.1) (grid_limits ht ha)).symm).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,count,divided_grid ht (mem_segment.mp hd).1,mul_comm]

lemma grid_inversion (ht : 0 ≤ t) :
    total (multiple 1) t = ∑' d : ℕ, (moebius d:ℝ) * count (t/(d:ℝ)^6) := by
  rw [grid_sieve ht]
  symm
  refine tsum_eq_sum ?_
  intro d hd
  by_cases he : d = 0
  · simp [he]
  have hp := Nat.pos_of_ne_zero he
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hp
  have hl : t < (d:ℝ) := lt_of_not_ge (fun h => hd (mem_segment.mpr ⟨hp,h⟩))
  have hu : t/(d:ℝ)^6 < 1 := by
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact hl.trans_le (le_self_pow₀ h₁ (by decide))
  rw [count_small (by positivity) hu,mul_zero]

end SquarefulTriples.Hyperbola
