module

public import TruthMines.Results.TwistDisks.Reflect
public import TruthMines.Results.TwistDisks.Right
public import TruthMines.Results.TwistClusters.Sieve

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # The left boundary of the interpolation strip -/

open scoped ComplexConjugate
open TwistClusters

variable {F : Family 3} {ε : ℝ}

private theorem split_level (q : ℕ) (f : Twist → ℂ) :
    (∑ x ∈ level q, f x) =
      (∑ x ∈ block q true, f x) + (∑ x ∈ block q false, f x) := by
  simpa [block] using (sum_filter_add_sum_filter_not (level q) (fun x => x.χ.Even) f).symm

private theorem estimate (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (hs : spectral F) (h : RootCancellation F.root) (hε : 0 < ε) (hε' : ε < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z : ℂ), z.re = -ε → ∀ q : ℕ, 0 < q →
      ‖∑ x ∈ level q, x.χ m * F.L x z‖ ≤
        C * (q:ℝ)^(2+4*ε) * (1+|z.im|)^6 := by
  obtain ⟨R,hR,hr⟩ := hf.uniform_reflection
  obtain ⟨D,hD,hd⟩ := dual_bound hf ha h hε
  have hR' : 0 < R := by linarith
  refine ⟨2*(R*D),by positivity,fun m z hz q hq => ?_⟩
  have H (b : Bool) : ‖∑ x ∈ block q b, x.χ m * F.L x z‖ ≤
      R*D * (q:ℝ)^(2+4*ε) * (1+|z.im|)^6 := by
    have hw : (1-conj z).re = 1+ε := by simp [hz]
    refine (reflect_block hf ha hs hR' hr q b m z (by linarith) (by linarith)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hd q hq b m _ hw) (by positivity)).trans ?_
    rw [hz,sub_neg_eq_add,Real.mul_rpow (by positivity) (by positivity)]
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    have he : (q:ℝ)^(2+4*ε) = (q:ℝ)^(3*(1/2+ε)) * (q:ℝ)^(1/2+ε) := by
      rw [← Real.rpow_add hq']
      ring_nf
    have ht : (1+|z.im|)^(3*(1/2+ε)) ≤ (1+|z.im|)^6 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by simp)
      push_cast
      linarith
    rw [he]
    calc
      _ ≤ R * ((q:ℝ) ^ (3 * (1/2 + ε)) * (1+|z.im|)^6) * (D * (q:ℝ)^(1/2+ε)) := by gcongr
      _ = _ := by ring
  rw [split_level]
  exact (norm_add_le _ _).trans ((add_le_add (H true) (H false)).trans (le_of_eq (by ring)))

theorem main_le (ha : ∀ x, x ∈ F.twists)
    {Q : ℝ} (hQ : 0 ≤ Q) (m : ℕ) :
    ‖mainTerm Q m‖ ≤ Q^2 := by
  have h := (budget (F := F) ha hQ).card hQ
  unfold mainTerm
  split
  · exact (norm_natCast _).le.trans h
  simp [sq_nonneg]

theorem left_edge (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (hs : spectral F) (h : RootCancellation F.root) (hε : 0 < ε) (hε' : ε < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ (m : ℕ) (z : ℂ), z.re = -ε →
      ‖remainder F Q m z‖ ≤ C * Q^(3+4*ε) * (1+|z.im|)^6 := by
  obtain ⟨C,hC,hc⟩ := estimate hf ha hs h hε hε'
  refine ⟨C+1,by positivity,fun Q hQ m z hz => ?_⟩
  have hp : 0 < Q := by linarith
  rw [remainder,sum_family,add_mul,add_mul,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have ht := Nat.floor_le hp.le
    have hb (q : ℕ) (hq : q ∈ Icc 1 ⌊Q⌋₊) :
        ‖∑ x ∈ level q, x.χ m * F.L x z‖ ≤ C * Q^(2+4*ε) * (1+|z.im|)^6 := by
      refine (hc m z hz q (mem_Icc.mp hq).1).trans ?_
      have hu := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans ht
      gcongr
    refine (norm_sum_le_of_le _ hb).trans ?_
    rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans (le_of_eq ?_)
    rw [show (3:ℝ)+4*ε = 1+(2+4*ε) by ring,Real.rpow_add hp 1,Real.rpow_one]
    ring
  refine (main_le ha hp.le m).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hQ
  push_cast
  linarith

end TruthMines.Results.TwistDisks
