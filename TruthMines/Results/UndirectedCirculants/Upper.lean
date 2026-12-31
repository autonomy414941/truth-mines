module

public import TruthMines.Results.UndirectedCirculants.Holes
public import TruthMines.Core.Combinatorics.PowerScaleCounting


/-! # A uniform upper bound for circulants with missing targets -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis TruthMines.Core.Combinatorics.PowerScaleCounting
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

theorem eventual_bound {k : ℕ} {E : ℕ → ℕ}
    (hE : Tendsto (fun d => (E d : ℝ) / (d : ℝ)^(k+1)) atTop (nhds 0))
    {u : ℝ} (hu : coefficient (k+1) < u) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 0 < n → Almost (k+1) d (E d) n →
      (n : ℝ) / (d : ℝ) ^ (k+1) ≤ u := by
  have hc := (bounds (Nat.succ_pos k)).1
  obtain ⟨N,hn⟩ := absorb (k+1) (overhead k) hc hu
  let m := N+1
  have hm : 0 < m := Nat.succ_pos _
  have hs := hn m (Nat.lt_succ_self _)
  filter_upwards [few_holes hm hE, eventually_ge_atTop m] with d hd hd'
  intro n hn ha
  have : NeZero n := ⟨hn.ne'⟩
  have hp := hm.trans_le hd'
  let a := d+4+2*(k+2)*(d/m+1)
  have he : (a : ℝ)*m ≤ ((m : ℝ)+overhead k)*d := by exact_mod_cast cost_bound k hd'
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (m:ℝ) ^ (k+1) by positivity)
  calc
    _ ≤ coefficient (k+1) * (a:ℝ)^(k+1) * (m:ℝ)^(k+1) :=
      mul_le_mul_of_nonneg_right (ha.bound (Nat.succ_pos _) hd) (by positivity)
    _ = coefficient (k+1) * ((a:ℝ)*m)^(k+1) := by rw [mul_pow, mul_assoc]
    _ ≤ coefficient (k+1) * (((m:ℝ)+overhead k)*d)^(k+1) := by gcongr
    _ ≤ u * (m:ℝ)^(k+1) * (d:ℝ)^(k+1) := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem graph_almost {h d n : ℕ} (E : ℕ) (hg : Circulant h 2 d n) :
    Almost h d E n := by
  obtain ⟨S,hz,hc,hs,hr,_⟩ := hg
  exact ⟨S,∅,hz,hc.le,hs.mpr rfl,by simp,fun x _ => hr x⟩

end TruthMines.Results.UndirectedCirculants
