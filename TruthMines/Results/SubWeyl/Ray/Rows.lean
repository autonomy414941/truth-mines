module

public import TruthMines.Results.SubWeyl.Ray.Normalize

/-!
# Orthogonal families of periodic coefficients

Orthogonality refers to the complete residue ring. We include rows of
smaller norm, as happens for characters extended by zero on nonunits.
Linearity on the critical line follows from the identity theorem.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Finset
open scoped ComplexConjugate

attribute [local instance] finiteRing

variable {N : ℕ} {q : NonzeroIdeal} {a : Fin N → Coefficients q}

def mixRows (a : Fin N → Coefficients q) (v : Fin N → ℂ) : Coefficients q :=
  fun r => ∑ i, v i * a i r

theorem mix_fixed (ha : ∀ i, Invariant q (a i)) (v : Fin N → ℂ) :
    Invariant q (mixRows a v) := by
  intro e z
  exact sum_congr rfl fun i _ => congrArg (fun x => v i*x) (ha i e z)

theorem linear (ha : ∀ i, Invariant q (a i)) (v : Fin N → ℂ)
    (j : ℤ) (hj : j ≠ 0) :
    value q (mixRows a v) j = fun s => ∑ i, v i * value q (a i) j s := by
  have h := continuation_exact q _ (mix_fixed ha v) j hj
  have H (i : Fin N) := continuation_exact q _ (ha i) j hj
  have hf : AnalyticOnNhd ℂ (value q (mixRows a v) j) Set.univ :=
    fun s _ => h.1.analyticAt s
  have hg : Differentiable ℂ (fun s => ∑ i, v i * value q (a i) j s) :=
    Differentiable.fun_sum fun i _ => (H i).1.const_mul _
  refine hf.eq_of_eventuallyEq (fun s _ => hg.analyticAt s) (z₀ := 2) ?_
  have hr : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hr] with s hs
  have hu := hasSum_sum (s := univ) (f := fun i I => v i * rayTerm psi gen q (a i) j s I)
    (fun i _ => ((H i).2 s hs).mul_left (v i))
  refine (h.2 s hs).unique (hu.congr_fun ?_)
  intro I
  simp only [rayTerm,mixRows,sum_mul,mul_assoc]

theorem gram (ha : OrthogonalRows q a) (v : Fin N → ℂ) :
    (∑ r, ‖mixRows a v r‖^2) = ∑ i, ‖v i‖^2 * ∑ r, ‖a i r‖^2 := by
  apply Complex.ofReal_injective
  simp only [mixRows,Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
    map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  rw [sum_eq_single i]
  · refine sum_congr rfl fun r _ => ?_
    ring
  · intro k _ hki
    have h := ha.2.2 k i hki
    rw [tsum_fintype] at h
    have h' (r : Res q) : v k * a k r * (conj (v i) * conj (a i r)) =
        v k * conj (v i) * (a k r * conj (a i r)) := by ring
    simp_rw [h',← mul_sum,h,mul_zero]
  · simp

theorem rows_bound (ha : OrthogonalRows q a) (v : Fin N → ℂ) :
    residueNorm q (mixRows a v)^2 ≤ ∑ i, ‖v i‖^2 := by
  rw [← mul_le_mul_iff_left₀ (Q_pos q),rms_sq,gram ha,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← rms_sq]
  have hs := pow_le_pow_left₀ (rms_nonneg _ _) (ha.2.1 i) 2
  rw [one_pow] at hs
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Q_pos q).le hs) (sq_nonneg _)

theorem orthogonal_bound (ha : OrthogonalRows q a) {j : ℤ} (hj : j ≠ 0) {s : ℂ} {D : ℝ}
    (h : ∀ b, ‖value q b j s‖ ≤ residueNorm q b * D) :
    (∑ i, ‖value q (a i) j s‖^2) ≤ D^2 := by
  let v := fun i => conj (value q (a i) j s)
  let S := ∑ i, ‖value q (a i) j s‖^2
  have he : value q (mixRows a v) j s = (S:ℂ) := by
    rw [linear ha.1 _ _ hj]
    simp only [v,S,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hn : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
  have hm := h (mixRows a v)
  rw [he,Complex.norm_of_nonneg hn] at hm
  have hl : residueNorm q (mixRows a v)^2 ≤ S := by
    simpa only [v,S,Complex.norm_conj] using rows_bound ha v
  have hh := pow_le_pow_left₀ hn hm 2
  rw [mul_pow] at hh
  have hw := hh.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  rcases hn.eq_or_lt with h₀|h₀
  · exact h₀.symm.le.trans (sq_nonneg _)
  · rw [sq] at hw
    exact (mul_le_mul_iff_right₀ h₀).mp hw

end TruthMines.Results.SubWeyl.Ray
