module

public import TruthMines.Results.PowerTwists.Representation
public import TruthMines.Results.RationalTwists.Support

/-!
# Prime support with the denominator included

One bound pays for every occupied slot once. For many points on
the same twist, we instead pay for the common label once and
keep just the slots where the correction exponent vanishes.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {m y l d : ℕ} {p : Point} {s : Fin m → ℕ}

lemma magnitude_bound (F : ℤ[X]) : ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Point, prim p →
    (magnitude F p : ℝ) ≤ K * ht p^F.natDegree := by
  obtain ⟨K,hK,h⟩ := form_upper F F.natDegree
  refine ⟨K+1,by linarith,?_⟩
  intro p hp
  have hh := ht_nonneg p
  rw [magnitude,Nat.cast_natAbs,Int.cast_abs]
  exact (h p (zero_lt_one.trans_le (ht_one hp))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma Split.pos (h : Split F p s y l d) : 0 < d := by
  rw [h.label]
  exact Nat.mul_pos h.part (extra_pos _ h.positive)

lemma Split.payment (h : Split F p s y l d) :
    magnitude F p * extra F.natDegree s = d * y^m := by rw [h.value,h.label]; ring

lemma Split.height (h : Split F p s y l d) :
    (d:ℝ) ≤ (magnitude F p : ℝ) * ht p^m := by
  have hp := Int.natAbs_pos.mpr h.primitive.1.ne'
  have hu : d ≤ magnitude F p * p.2.natAbs^m := by
    have ha := Nat.mul_pos h.part (pow_pos h.root m)
    rw [h.value,h.label]
    apply Nat.le_of_dvd (Nat.mul_pos ha (pow_pos hp _))
    exact mul_dvd_mul (dvd_mul_right ..) (h.den ▸ extra_dvd _ s)
  apply (Nat.cast_le.mpr hu).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _) (by positivity)

lemma Split.bare (h : Split F p s y l d) :
    (PowerTwists.bare F.natDegree s : ℝ)^m ≤ ht p^(m.gcd F.natDegree) := by
  have hp := Int.natAbs_pos.mpr h.primitive.1.ne'
  have hd := bare_dvd F.natDegree s
  rw [h.den] at hd
  have he := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (pow_pos hp _) hd)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs] at he
  exact he.trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _)

lemma support_bound (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Point, regular f p → ∀ (s : Fin m → ℕ) (y l d : ℕ),
      Split F p s y l d → ∃ g : ℕ, 0 < g ∧
        (g : ℝ) ≤ K * ht p^(f.P.natDegree+2-(F.natDegree+1)) ∧
        Supports (raw f p) (g * (l*y*∏ i, s i)) := by
  obtain ⟨K,hK,h⟩ := cover_cost f (show F.natDegree ≤ F.natDegree+1 by omega) le_rfl
  refine ⟨K,hK,?_⟩
  intro p hp s y l d hs
  obtain ⟨g,hg,hg'⟩ := h p hp
  rw [form_raise le_rfl _ hp.1.1.ne',pow_one,Int.natAbs_mul,← magnitude,hs.value,← hs.den] at hg'
  have h₀ : 0 < g := Nat.pos_of_mul_pos_right hg'.1
  have hv := prod_pos (s := univ) (fun i _ => hs.positive i)
  refine ⟨g,h₀,hg,hg'.enlarge (k := m)
    (Nat.mul_pos h₀ (Nat.mul_pos (Nat.mul_pos hs.part hs.root) hv)) ?_⟩
  rw [mul_pow,mul_pow,mul_pow]
  exact mul_dvd_mul (dvd_pow_self _ hm.ne')
    (mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ hm.ne') dvd_rfl) (denom_dvd s))

lemma shared_support (h : Split F p s y l d) {g : ℕ} (hg : 0 < g)
    (hs : Supports (raw f p) (g * (l*y*∏ i, s i))) :
    Supports (raw f p) (d * (g*y*bare F.natDegree s)) := by
  refine hs.enlarge (k := 1) (Nat.mul_pos h.pos (Nat.mul_pos (Nat.mul_pos hg h.root)
    (bare_pos _ h.positive))) ?_
  rw [pow_one,h.label]
  apply (mul_dvd_mul_left g (mul_dvd_mul_left (l*y) (exposed F.natDegree s))).trans
  apply dvd_of_eq
  ring

end PowerTwists
