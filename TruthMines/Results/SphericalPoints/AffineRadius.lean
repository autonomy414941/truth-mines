module

public import TruthMines.Results.SphericalPoints.Orientations

/-!
# Bézout bounds on the real unit interval
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f : Chart s e} {k : ℕ}

lemma poly_bound {p : ℤ[X]} {m : ℕ} {C t : ℝ} (hd : p.natDegree ≤ m)
    (hc : ∀ i, |(p.coeff i : ℝ)| ≤ C) (ht : |t| ≤ 1) :
    |eval t (p.map (Int.castRingHom ℝ))| ≤ (m+1 : ℝ) * C := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hd))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (m+1), C := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_pow, coeff_map]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans
        (hc i)
    _ = _ := by simp

lemma coords_small {x : Slot → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : height s e x ≤ a^s.m) (i : Slot) : |x i| ≤ a := by
  apply le_of_pow_le_pow_left₀ (s.ppos i).ne' ha
  exact ((le_mul_of_one_le_left (by positivity) (e.lower i)).trans
    ((term_le _ _ _ i).trans h)).trans
    (pow_le_pow_of_le_one ha ha' (s.p_le_m i))

def radiusFactor (s : Signature) (e : Equation) (k : ℕ) :=
  2 * (denom s : ℝ) * (s.m + 1 : ℝ) * e.W^k

lemma factor_ge (s : Signature) (e : Equation) (k : ℕ) : 1 ≤ radiusFactor s e k := by
  unfold radiusFactor
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two (by exact_mod_cast denom_pos s))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))) (one_le_pow₀ e.one_le)

theorem BoundedBezout.separation (h : BoundedBezout f k) {a t : ℝ}
    (ht : |t| ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : height s e (coords s (f.over ℝ) (1,t)) ≤ a^s.m) :
    1 ≤ radiusFactor s e k * a := by
  obtain ⟨_,p,q,hp,hq,h₁,h₂,he⟩ := h
  have E := congrArg (fun g : ℤ[X] => eval t (g.map (Int.castRingHom ℝ))) he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    eval_add, eval_mul, eval_C, Int.coe_castRingHom, Chart.over_model] at E
  have hb (i : Slot) : |(denom s : ℝ) * eval t (f.over ℝ i)| ≤ denom s * a := by
    rw [abs_mul, Nat.abs_cast, ← hom_eval ((f.identities ℝ).degree i)]
    exact mul_le_mul_of_nonneg_left (coords_small ha ha' hh i) (Nat.cast_nonneg _)
  have hc : 1 ≤ |(f.res : ℝ)| := by
    have hh := Int.natAbs_pos.mpr f.res_ne
    simpa using (show (1 : ℝ) ≤ f.res.natAbs by exact_mod_cast hh)
  rw [← E] at hc
  refine (hc.trans (abs_add_le ..)).trans ?_
  rw [abs_mul, abs_mul _ (eval t (q.map (Int.castRingHom ℝ)))]
  exact (add_le_add (mul_le_mul (hb .a) (poly_bound hp h₁ ht) (abs_nonneg _) (by positivity))
      (mul_le_mul (hb .b) (poly_bound hq h₂ ht) (abs_nonneg _) (by positivity))).trans_eq
    (by unfold radiusFactor; ring)

end SphericalPoints
