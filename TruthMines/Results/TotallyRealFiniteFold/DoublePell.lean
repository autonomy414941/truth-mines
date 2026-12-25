module

public import TruthMines.Results.TotallyRealFiniteFold.PellParameters
public import TruthMines.Results.TotallyRealFiniteFold.PellRatio

/-!
# Two Pell equations with the same input

At the largest distinguished conjugate, both indices are forced to be
the input itself. This turns the comparison of the two second coordinates
into a bound on the parameter, hence ultimately on all witnesses.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Real

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def DoublePell (q : ℕ) (a t H : 𝓞 K) : Prop :=
  ∃ F G, Link a t F ∧ Link (4 * a) t G ∧
    ∀ w, ev w F ^ 2 ≤ ev w H ∧ ev w G ^ 2 ≤ ev w H ∧
      Ratio q (ev w a) (ev w F ^ 2) (ev w G ^ 2)

variable {v : InfinitePlace K} {q N : ℕ} {a t H : 𝓞 K}

theorem DoublePell.pin (h : DoublePell q a t H) (ha : Shape N v a) (hn : Threshold K N)
    (ht : Small (ev v a) t) (ht0 : 0 ≤ ev v t) {E : ℝ} (he : 0 ≤ E)
    (hh : ev v H ≤ exp E)
    (hcut : ∀ i : ℕ, (2 : ℝ) ^ i ≤ 2 * exp E → (4 * (i : ℝ)) ^ places K < ev v a) :
    ∃ n : ℕ, t = n ∧ ev v a ≤ parameterBound q n := by
  obtain ⟨F, G, hf, hg, hu⟩ := h
  obtain ⟨hF, hG, hr⟩ := hu v
  obtain ⟨i, hi, hfi⟩ := hf.pin (ha.tall hn) le_rfl ht ht0 he (hF.trans hh) hcut
  have ha' := (ha.tall hn).large
  have h4 : ev v a ≤ ev v (4 * a) := by rw [map_mul, map_ofNat]; linarith
  obtain ⟨j, hj, hgj⟩ := hg.pin (ha.quadruple hn) h4 ht ht0 he (hG.trans hh) hcut
  have hij : i = j := Nat.cast_injective (R := 𝓞 K) (hi.symm.trans hj)
  subst j
  rw [hfi, hgj, map_mul, map_ofNat] at hr
  exact ⟨i, hi, hr.bound ha'⟩

private lemma pell_height {x U : ℝ} (hx : 2 ≤ x) (hu : 2 * x ≤ U) (n : ℕ) :
    pellY x n ^ 2 ≤ (U ^ n) ^ 2 := by
  apply pow_le_pow_left₀ (pell_nonneg hx n).2
  cases n with
  | zero => simp
  | succ k =>
    exact (pell_bounds hx k).2.trans ((pow_le_pow_left₀ (by linarith) hu k).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)))

theorem DoublePell.realize (ha : Shape N v a) (hn : Threshold K N)
    {n : ℕ} (hn' : 1 ≤ n) {U : ℝ} (hu : ev v a ≤ U)
    (h2 : U ^ 2 ≤ ((2 : ℝ) ^ n) ^ q)
    (h4 : ∀ w, 4 ≤ ev w H) (hh : ∀ w, ((8 * U) ^ n) ^ 2 ≤ ev w H) :
    DoublePell q a n H := by
  refine ⟨_, _, pell_link a n, pell_link (4 * a) n, fun w => ?_⟩
  by_cases hw : w = v
  · subst w
    have hl := (ha.tall hn).large
    rw [(map_pell (ev v) a n).2, (map_pell (ev v) (4 * a) n).2, map_mul, map_ofNat]
    exact ⟨(pell_height hl (by linarith : 2 * ev v a ≤ 8 * U) n).trans (hh v),
      (pell_height (by linarith : 2 ≤ 4 * ev v a) (by linarith : 2 * (4 * ev v a) ≤ 8 * U)
        n).trans (hh v),
      ratio_large hl hn' ((pow_le_pow_left₀ (by linarith) hu 2).trans h2)⟩
  · have hf := (((pell_solves a n).map (ev w)).small ((ha.tall hn).2 w hw)).2
    have hg := (((pell_solves (4 * a) n).map (ev w)).small ((ha.quadruple hn).2 w hw)).2
    have hs (x : ℝ) (hx : |x| ≤ 2) : x ^ 2 ≤ ev w H := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (by linarith [h4 w])
    exact ⟨hs _ hf, hs _ hg, ratio_small q ((ha.2 w hw).trans (by norm_num)) hf⟩

end TruthMines.Results.TotallyRealFiniteFold
