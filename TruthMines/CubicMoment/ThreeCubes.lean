import TruthMines.CubicMoment.Moment

/-! # The exponent for sums of three positive cubes -/

open Finset Filter Real
open scoped Classical
noncomputable section
namespace CubicMoment

def represented (N : ℕ) := (Icc 1 N).filter fun n =>
  ∃ x : Triple, (∀ i, 0 < x i) ∧ cubes x = n

lemma represent (B N : ℕ) (h : 3*B^3 ≤ N) :
    Set.MapsTo cubes (↑(triples B)) (↑(represented N)) := by
  intro x hx
  have hb := mem_triples.mp hx
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,x,fun i => (hb i).1,rfl⟩
  · have := (hb 0).1
    change 0 < cubes x
    rw [cubes,Fin.sum_univ_three]
    positivity
  apply le_trans _ h
  have ht := sum_le_sum (s := (univ : Finset J)) fun i _ =>
    Nat.pow_le_pow_left (hb i).2 3
  simpa only [cubes,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using ht

lemma cauchy (B N : ℕ) (h : 3*B^3 ≤ N) :
    ((B:ℝ)^3)^2 ≤ #(represented N) * energy cubes (triples B) := by
  let f (n) := (#{x ∈ triples B | cubes x = n} : ℝ)
  have he : ∑ n ∈ represented N, f n = (B:ℝ)^3 := by
    unfold f
    rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (represent B N h),triples_card,Nat.cast_pow]
  have hc := sum_mul_sq_le_sq_mul_sq (represented N) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he] at hc
  rw [energy_fibers (represent B N h)]
  exact hc

lemma fitting {N : ℕ} (hn : 3 ≤ N) :
    ∃ B : ℕ, 0 < B ∧ B ≤ N ∧ 3*B^3 ≤ N ∧ N ≤ 24*B^3 := by
  let t := (range (N+1)).filter fun B => 3*B^3 ≤ N
  have ht : t.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa⟩⟩
  let B := t.max' ht
  obtain ⟨h,hb⟩ := mem_filter.mp (t.max'_mem ht)
  have hp : 1 ≤ B := t.le_max' 1 (mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa⟩)
  have hu : N < 3*(B+1)^3 := by
    by_contra! hh
    have hw := Nat.le_self_pow (by decide : 3 ≠ 0) (B+1)
    have hm : B+1 ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
    exact Nat.not_succ_le_self B (t.le_max' _ hm)
  refine ⟨B,hp,Nat.lt_succ_iff.mp (mem_range.mp h),hb,hu.le.trans ?_⟩
  have hv := Nat.pow_le_pow_left (show B+1 ≤ 2*B by omega) 3
  rw [mul_pow] at hv
  omega

/-- At least `c_ε N^(1-ε)` distinct integers in `[1,N]` are sums of three positive cubes. -/
theorem three_cubes {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 ≤ N → c * (N:ℝ)^(1-ε) ≤ #(represented N) := by
  obtain ⟨A,hA,h⟩ := sixth_moment hε
  refine ⟨(24*A)⁻¹,by positivity,?_⟩
  intro N hn
  obtain ⟨B,hB,hbn,hb,hu⟩ := fitting hn
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : energy cubes (triples B) ≤ A * ((B:ℝ)^3 * (N:ℝ)^ε) := by
    apply (h B hB).trans
    rw [rpow_add (by positivity),show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
    gcongr
  have he := (cauchy B N hb).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have hl : (B:ℝ)^3 ≤ #(represented N) * (A * (N:ℝ)^ε) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (B:ℝ)^3 by positivity)
    linarith only [he]
  have hn' : (N:ℝ) ≤ 24 * (B:ℝ)^3 := by exact_mod_cast hu
  rw [rpow_sub hp,rpow_one,inv_mul_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  linarith only [hl,hn']

end CubicMoment
