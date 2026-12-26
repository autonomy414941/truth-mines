module

public import TruthMines.Results.SphericalPoints.Normal

/-!
# Size of normalized forms and separation from the origin
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

lemma variation {n : ℕ} (f : ℝ[X]) {C l z : ℝ}
    (hc : ∀ i, |f.coeff i| ≤ C) (hl : |l| ≤ 1) (hz : |z| ≤ 1) :
    |hom n f (l,z) - f.coeff 0*l^n| ≤ n*C * |z| := by
  rw [hom, sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range n, C * |z| := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      exact mul_le_mul
        ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hl)).trans
          (hc _)) (pow_le_of_le_one (abs_nonneg _) hz (Nat.succ_ne_zero i))
        (by positivity) ((abs_nonneg _).trans (hc 0))
    _ = _ := by simp [mul_assoc]

namespace Normal

variable (s : Signature)

lemma coeff_mem (i : Slot) (k : ℕ) :
    (fun t : Normal s => (t.F i).coeff k) ∈ (scale s).growth := by
  refine family (fun t : Normal s => t.eqs) (scale s).divides ?_ ?_ (slope_mem s)
    (spans s) i k
  · intro j
    exact ⟨1,fun t => (t.e.upper j).trans (pow_one _).symm.le⟩
  · intro j
    exact (scale s).bounded 1 (fun t => t.val_le j)

theorem coeff_bound : ∃ k : ℕ, ∀ (t : Normal s) (i : Slot) (l : ℕ),
    |(t.F i).coeff l| ≤ t.e.W^k := by
  let f (z : Slot × Fin (s.m+1)) (t : Normal s) := (t.F z.1).coeff z.2
  obtain ⟨k,hk⟩ := (scale s).uniform f fun z => coeff_mem _ z.1 z.2
  refine ⟨k,fun t i l => ?_⟩
  by_cases hl : l ≤ s.m
  · exact hk (i,⟨l,Nat.lt_succ_of_le hl⟩) t
  · have hh := (t.eqs.degree i).trans (s.le_m i)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (t.F i).natDegree < l), abs_zero]
    exact pow_nonneg t.e.pos.le _

variable {s} (t : Normal s)

private lemma top_lower (i : Slot) (v : ℝ) (hv : 1 ≤ |t.e.real i| * |v|^s.p i) :
    1 ≤ t.e.W * |v| ∧ |t.x i| ≤ |v| := by
  refine ⟨?_, ?_⟩
  · rcases le_total |v| 1 with hl|hl
    · exact hv.trans (mul_le_mul (t.e.upper _)
        (pow_le_of_le_one (abs_nonneg _) hl (s.ppos i).ne') (by positivity) t.e.pos.le)
    · exact one_le_mul_of_one_le_of_one_le t.e.one_le hl
  · apply le_of_pow_le_pow_left₀ (s.ppos i).ne' (abs_nonneg _)
    exact le_of_mul_le_mul_left ((t.small i).trans hv) (abs_pos.mpr (t.e.real_ne i))

theorem away {C l z : ℝ} (hc : ∀ i k, |(t.F i).coeff k| ≤ C) (hl : |l| ≤ 1/2)
    (hz : |z| ≤ 1) (ht : 1 ≤ height s t.e (coords s t.F (l,z))) :
    1 ≤ 2*t.e.W*s.m*C * |z| := by
  obtain ⟨i,hi⟩ := exists_max s t.e (coords s t.F (l,z))
  let v := hom (s.n i) (t.F i) (l,z)
  have hv : 1 ≤ |t.e.real i| * |v|^s.p i := ht.trans hi.ge
  obtain ⟨h₁,h₂⟩ := t.top_lower i v hv
  have hw : |(t.F i).coeff 0*l^s.n i| ≤ |v| * (1/2) := by
    rw [abs_mul, abs_pow, coeff_zero_eq_eval_zero]
    exact mul_le_mul h₂ ((pow_le_of_le_one (abs_nonneg _) (by linarith : |l| ≤ 1)
      (s.npos _).ne').trans hl) (by positivity) (abs_nonneg _)
  have hd : |v - (t.F i).coeff 0*l^s.n i| ≤ s.m*C * |z| :=
    (variation _ (hc i) (by linarith) hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast s.le_m i)
        ((abs_nonneg _).trans (hc i 0))) (abs_nonneg _))
  have hm : |v| ≤ 2*(s.m*C * |z|) := by linarith [abs_sub_abs_le_abs_sub v ((t.F i).coeff 0*l^s.n i)]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hm t.e.pos.le).trans ?_)
  exact le_of_eq (by ring)

end Normal

end SphericalPoints
