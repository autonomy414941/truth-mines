module

public import TruthMines.Results.PowerTwists.Support

/-!
# The genus inequality as a saving in logarithmic height

Besides the twist itself, the prime support costs a factor whose
m-th power has growth at most H^(mN−1), for N the degree of the
cover. In particular there is room to charge a fixed positive
fraction of the logarithm of the twist at each point.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {m : ℕ}

private lemma budget_degree (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    m * (f.P.natDegree+2-(F.natDegree+1)) + F.natDegree + m.gcd F.natDegree + 1 ≤
    m * f.P.natDegree := by
  have he := Nat.sub_add_cancel (degree_space f (n := F.natDegree+1) le_rfl)
  have h := congrArg (m * ·) he
  nlinarith only [h,hg]

lemma budget (hm : 0 < m) (hF : F.Monic)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ B C : ℝ, ∀ (d : ℕ) (p : Point), Free m d → represents F m d p → regular f p →
      ∃ a : ℕ, 0 < a ∧ Supports (raw f p) (d*a) ∧
        m * log (a:ℝ) ≤ B + ((m:ℝ) * f.P.natDegree - 1) * log (ht p) ∧
        log (d:ℝ) ≤ C + ((F.natDegree:ℝ) + m) * log (ht p) := by
  obtain ⟨K,hK,h⟩ := support_bound f hm
  obtain ⟨A,hA,h'⟩ := magnitude_bound F
  have hA' := zero_lt_one.trans_le hA
  refine ⟨log (K^m * A),log A,?_⟩
  intro d p hd hp hr
  obtain ⟨s,y,l,u⟩ := choose_split hm hF hd hp
  obtain ⟨g,hg₀,hg',hs⟩ := h p hr s y l d u
  have hh := ht_one hp.1
  have hh' := zero_lt_one.trans_le hh
  have hu := h' p hp.1
  let a := g*y*bare F.natDegree s
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos hg₀ u.root) (bare_pos _ u.positive)
  refine ⟨a,ha,shared_support f u hg₀ hs,?_,?_⟩
  · have hy : (y:ℝ)^m ≤ (magnitude F p:ℝ) := by
      exact_mod_cast (show y^m ≤ magnitude F p by
        rw [u.value]; exact Nat.le_mul_of_pos_left _ u.part)
    let e := f.P.natDegree+2-(F.natDegree+1)
    let q := m*e + F.natDegree + m.gcd F.natDegree
    have hu' : (a:ℝ)^m ≤ K^m*A * ht p^q := by
      rw [show (a:ℝ) = g*y*(bare F.natDegree s:ℝ) by simp [a],mul_pow,mul_pow]
      apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hg' m)
        (hy.trans hu) (by positivity) (by positivity)) u.bare (by positivity) (by positivity)).trans_eq
      unfold q e
      rw [mul_pow,← pow_mul,pow_add,pow_add,mul_comm m]
      ring
    have hlog := log_le_log (by positivity) hu'
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hlog
    apply hlog.trans
    have hi : (q:ℝ)+1 ≤ (m:ℝ)*f.P.natDegree := by exact_mod_cast budget_degree f hg
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hi]) (log_nonneg hh))
  have hd' := u.pos
  have hv := log_le_log (by positivity : 0 < (d:ℝ)) (u.height.trans
    (mul_le_mul_of_nonneg_right hu (show 0 ≤ ht p^m by positivity)))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hv
  linarith only [hv]

end PowerTwists
