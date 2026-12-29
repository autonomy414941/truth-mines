module

public import TruthMines.Results.MetricVoting.Model
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Realizing two-level biased metrics without distance ties

Collapse the favored candidates and the voters who put all of them first.
A charged voter is at distance one from every candidate down to the last
favored candidate and at distance three thereafter. A small additive metric
makes all rankings strict. The construction also works for a single favorite
with every voter charged.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting

open Finset

variable {V C : Type} {P : V → C → ℕ}

/-- A cut after the last favored candidate on each ballot. Only voters who rank
all favorites above all outsiders may be left uncharged. -/
structure Cut (P : V → C → ℕ) where
  charged : V → Bool
  outside : C → Bool
  last : V → ℕ
  after_out : ∀ v c, last v < P v c → outside c = true
  free : ∀ v c, charged v = false → outside c = true → last v < P v c

namespace Cut

variable (s : Cut P)

def base (v : V) (c : C) : ℕ :=
  (if s.charged v then 1 else 0) + (if s.last v < P v c then 2 else 0)

def sumCost [Fintype V] (c : C) : ℝ := ((∑ v, s.base v c : ℕ) : ℝ)

/- The off-diagonal formulas also obey the triangle inequality before we
set the diagonal to zero. -/
private def raw : V ⊕ C → V ⊕ C → ℕ
  | .inl v, .inl w => (if s.charged v then 1 else 0) + (if s.charged w then 1 else 0)
  | .inr a, .inr b => if s.outside a ∨ s.outside b then 2 else 0
  | .inl v, .inr a | .inr a, .inl v => s.base v a

private theorem raw_comm (x y : V ⊕ C) : s.raw x y = s.raw y x := by
  cases x <;> cases y <;> simp only [raw, add_comm, or_comm]

private theorem raw_triangle (x y z : V ⊕ C) :
    s.raw x z ≤ s.raw x y + s.raw y z := by
  cases x <;> cases y <;> cases z <;> simp only [raw, base]
  · omega
  · rename_i v w a
    have H := s.free w a
    have K := s.after_out v a
    split_ifs <;> simp_all
  · omega
  · rename_i v a b
    have H := s.after_out v b
    split_ifs <;> simp_all
  · rename_i a v w
    have H := s.free v a
    have K := s.after_out w a
    split_ifs <;> simp_all
  · rename_i a v b
    have H := s.free v a
    have K := s.free v b
    split_ifs <;> simp_all
  · rename_i a b v
    have H := s.after_out v a
    split_ifs <;> simp_all
  · split_ifs <;> simp_all

private def extra (P : V → C → ℕ) : V ⊕ C → V ⊕ C → ℕ
  | .inl v, .inr a | .inr a, .inl v => P v a
  | _, _ => 0

variable [Fintype C]

private def bump (P : V → C → ℕ) (x y : V ⊕ C) : ℝ :=
  (Fintype.card C : ℝ) + 1 + extra P x y

private theorem bump_triangle (h : Valid P) (x y z : V ⊕ C) :
    bump P x z ≤ bump P x y + bump P y z := by
  have he : extra P x z ≤ Fintype.card C := by
    cases x <;> cases z <;> simp only [extra] <;> first | exact Nat.zero_le _ | exact ((h _).2 _).le
  unfold bump
  linarith [Nat.cast_le (α := ℝ) |>.mpr he, Nat.cast_nonneg (α := ℝ) (extra P x y),
    Nat.cast_nonneg (α := ℝ) (extra P y z)]

variable [DecidableEq V] [DecidableEq C]

private def perturbed (ε : ℝ) (x y : V ⊕ C) : ℝ :=
  if x = y then 0 else (s.raw x y : ℝ) + ε * bump P x y

private theorem perturbed_nonneg {ε : ℝ} (he : 0 < ε) (x y : V ⊕ C) :
    0 ≤ s.perturbed ε x y := by
  unfold perturbed bump
  split <;> positivity

@[instance_reducible]
private def strictMetric (h : Valid P) {ε : ℝ} (he : 0 < ε) : MetricSpace (V ⊕ C) where
  dist := s.perturbed ε
  dist_self := by intro x; simp [perturbed]
  dist_comm := by
    intro x y
    have e : extra P x y = extra P y x := by cases x <;> cases y <;> rfl
    simp only [perturbed, s.raw_comm x y, bump, e, eq_comm (a := x)]
  dist_triangle := by
    intro x y z
    by_cases hxy : x = y
    · subst y; simp [perturbed]
    by_cases hyz : y = z
    · subst z; simp [perturbed]
    by_cases hxz : x = z
    · rw [show s.perturbed ε x z = 0 by simp [perturbed, hxz]]
      exact add_nonneg (s.perturbed_nonneg he _ _) (s.perturbed_nonneg he _ _)
    simp only [perturbed, ite_eq_right hxy, ite_eq_right hyz, ite_eq_right hxz]
    have r : (s.raw x z : ℝ) ≤ s.raw x y + (s.raw y z : ℝ) := by
      exact_mod_cast s.raw_triangle x y z
    linarith [mul_le_mul_of_nonneg_left (bump_triangle h x y z) he.le]
  eq_of_dist_eq_zero := by
    intro x y hxy
    by_contra hn
    simp only [perturbed, ite_eq_right hn, bump] at hxy
    exact (ne_of_gt (by positivity)) hxy

private theorem dist_cross (h : Valid P) {ε : ℝ} (he : 0 < ε) (v : V) (c : C) :
    (s.strictMetric h he).dist (.inl v) (.inr c) =
      (s.base v c : ℝ) + ε * bump P (.inl v) (.inr c) := by
  change s.perturbed _ _ _ = _
  simp [perturbed, raw]

private theorem realizes (h : Valid P) {ε : ℝ} (he : 0 < ε) :
    Realizes P (s.strictMetric h he) := by
  intro v a b hab
  rw [s.dist_cross, s.dist_cross]
  have hb : s.base v a ≤ s.base v b := by unfold base; split_ifs <;> omega
  apply add_lt_add_of_le_of_lt (Nat.cast_le.mpr hb)
  apply mul_lt_mul_of_pos_left _ he
  simp only [bump, extra, add_lt_add_iff_left, Nat.cast_lt, hab]

variable [Fintype V] [Nonempty V]

private def slope (P : V → C → ℕ) (c : C) : ℝ :=
  ∑ v : V, bump P (.inl v) (.inr c)

omit [DecidableEq V] [DecidableEq C] in
private theorem slope_pos (P : V → C → ℕ) (c : C) : 0 < slope P c :=
  Finset.sum_pos (fun _ _ => by unfold bump; positivity) univ_nonempty

omit [Nonempty V] in
private theorem cost_eq (h : Valid P) {ε : ℝ} (he : 0 < ε) (c : C) :
    cost (s.strictMetric h he) c = s.sumCost c + ε * slope P c := by
  simp only [cost, s.dist_cross, sumCost, slope, Nat.cast_sum, sum_add_distrib, mul_sum]

/-- The perturbation keeps the common distance on every pair of distinct
candidate names with at least one outside the favored set. -/
theorem beats_preserving (h : Valid P) (p : Lottery C) (a : C) {D : ℝ}
    (hD : max D 0 * s.sumCost a < ∑ c, p.prob c * s.sumCost c) :
    ∃ (d : MetricSpace (V ⊕ C)) (b : C), Realizes P d ∧
      0 < cost d b ∧ (∀ c, cost d b ≤ cost d c) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ i j : C, i ≠ j →
        s.outside i = true ∨ s.outside j = true → d.dist (.inr i) (.inr j) = r) ∧
      D * cost d b < ∑ c, p.prob c * cost d c := by
  let G := (∑ c, p.prob c * s.sumCost c) - max D 0 * s.sumCost a
  have hg : 0 < G := sub_pos.mpr hD
  have hs : 0 < slope P a := slope_pos _ _
  have ht : 0 < max D 0 * slope P a + 1 := by positivity
  obtain ⟨ε, he, hε⟩ := exists_between (div_pos hg ht)
  have hc := (lt_div_iff₀ ht).mp hε
  let d := s.strictMetric h he
  have hb (b : C) : s.sumCost b < cost d b := by
    rw [show cost d b = _ from s.cost_eq h he b]
    exact lt_add_of_pos_right _ (mul_pos he (slope_pos _ _))
  obtain ⟨b, _, hm⟩ := univ.exists_min_image (cost d) ⟨a, mem_univ a⟩
  have hp : 0 < cost d b := lt_of_le_of_lt (by unfold sumCost; positivity) (hb b)
  refine ⟨d, b, s.realizes h he, hp, fun c => hm c (mem_univ c), ?_, ?_⟩
  · refine ⟨2 + ε * ((Fintype.card C : ℝ) + 1),by positivity,fun i j hij hij' => ?_⟩
    change s.perturbed ε (.inr i) (.inr j) = _
    simp [perturbed,raw,hij,hij',bump,extra]
  calc
    D * cost d b ≤ max D 0 * cost d a :=
      mul_le_mul (le_max_left _ _) (hm a (mem_univ a)) hp.le (le_max_right _ _)
    _ < ∑ c, p.prob c * s.sumCost c := by
      rw [show cost d a = _ from s.cost_eq h he a]
      unfold G at hc
      linarith
    _ ≤ _ := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb c).le (p.nonneg c)

/-- Any strict gap against a benchmark in the collapsed geometry survives with
distinct points, strict preferences and comparison to the true minimum. -/
theorem beats (h : Valid P) (p : Lottery C) (a : C) {D : ℝ}
    (hD : max D 0 * s.sumCost a < ∑ c, p.prob c * s.sumCost c) : Beats P p D := by
  obtain ⟨d,b,hr,hb,hm,_,hg⟩ := s.beats_preserving h p a hD
  exact ⟨d,b,hr,hb,hm,hg⟩

end Cut
end TruthMines.MetricVoting
