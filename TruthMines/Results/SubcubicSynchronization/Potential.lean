module

public import TruthMines.Results.SubcubicSynchronization.Mass

/-!
# A variational comparison on the state space

The potential of a mass vector is the sum of `x / (1 + x)` over
coordinates. For fixed mass, transport followed by a collapse can only
lower this potential. Price each letter at `c`, penalize initial mass,
and take an approximate maximum against the worst word. A single
response to an arbitrary mass vector then gives a comparison with
*every* prefix of the maximizing vector.

An exact tangent identity translates the comparison at a mixture of
prefixes into a bound on the dispersion of each output.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.SubcubicSynchronization

variable {Q α I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]

/-- Bounded increasing concave utility on the nonnegative half-line. -/
noncomputable def utility (x : ℝ) : ℝ := x / (1+x)

/-- Exact gap between the tangent at `y` and the graph at `x`. -/
noncomputable def gap (x y : ℝ) : ℝ := (x-y)^2 / ((1+x) * (1+y)^2)

lemma utility_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ utility x :=
  div_nonneg hx (by positivity)

lemma utility_le_one {x : ℝ} (hx : 0 ≤ x) : utility x ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < 1+x)).mpr (by linarith)

lemma gap_nonneg {x y : ℝ} (hx : 0 ≤ x) : 0 ≤ gap x y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))

lemma gap_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap x y = utility y + (x-y) * ((1+y)^2)⁻¹ - utility x := by
  unfold utility gap
  field_simp
  ring

lemma utility_gain {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    utility (x+z) - utility x = z / ((1+x)*(1+x+z)) := by
  unfold utility
  field_simp
  ring

lemma utility_increase {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    utility x ≤ utility (x+z) := by
  rw [← sub_nonneg, utility_gain hx hz]
  positivity

lemma utility_low {x z t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hz : t ≤ z) : t/6 ≤ utility (x+z) - utility x := by
  have he : utility (x+t) ≤ utility (x+z) := by
    simpa [add_assoc] using utility_increase (add_nonneg hx ht) (sub_nonneg.mpr hz)
  refine le_trans ?_ (sub_le_sub_right he _)
  rw [utility_gain hx ht]
  gcongr
  exact (mul_le_mul (by linarith : 1+x ≤ 2) (by linarith : 1+x+t ≤ 3)
    (by positivity) (by norm_num)).trans (by norm_num)

lemma gap_average (μ x : I → ℝ) (hu : ∑ i, μ i = 1)
    (hx : ∀ i, 0 ≤ x i) {y : ℝ} (hy : 0 ≤ y) (he : ∑ i, μ i * x i = y) :
    ∑ i, μ i * gap (x i) y = utility y - ∑ i, μ i * utility (x i) := by
  simp_rw [fun i => gap_identity (hx i) hy, mul_sub, mul_add, ← mul_assoc, mul_sub,
    sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul]
  simp [hu, he, ← Finset.sum_mul]

/-- Sum of utilities. -/
noncomputable def potential (p : Q → ℝ) : ℝ := ∑ x, utility (p x)

omit [DecidableEq Q] in
lemma potential_nonneg {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ potential p :=
  sum_nonneg fun x _ => utility_nonneg (hp x)

omit [DecidableEq Q] in
lemma potential_le {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) : potential p ≤ Fintype.card Q := by
  simpa [potential] using sum_le_sum (s := univ) fun x _ => utility_le_one (hp x)

/-- A single mass vector which can be tested after any prefix. -/
structure Anchor (A : Automaton Q α) (c : ℝ) (p : Q → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  size : total p ≤ 100 * Fintype.card Q + c
  compare : ∀ q : Q → ℝ, (∀ x, 0 ≤ q x) → ∃ w : List α,
    c * w.length ≤ 100 * Fintype.card Q + c + total q ∧
    ∀ u : List α, 100 * (potential (A.pushMap w q) - potential (A.pushMap (u ++ w) p)) ≤
      total q - total p + c * (2 + u.length)

theorem exists_anchor (A : Automaton Q α) {c : ℝ} (hc : 0 < c) : ∃ p, Anchor A c p := by
  let X := {z : ℝ | ∃ p : Q → ℝ, (∀ x, 0 ≤ p x) ∧
    ∀ w : List α, z ≤ 100 * potential (A.pushMap w p) + c * w.length - total p}
  have hx : (0 : ℝ) ∈ X := by
    refine ⟨0, fun _ => le_rfl, fun w => ?_⟩
    have h := potential_nonneg (A.pushMap_nonneg (p := (0 : Q → ℝ)) (fun _ => le_rfl) w)
    rw [show total (0 : Q → ℝ) = 0 by simp [total], sub_zero]
    positivity
  have hb : ∀ z ∈ X, z ≤ 100 * Fintype.card Q := by
    rintro z ⟨p, hp, he⟩
    have h := he []
    rw [Automaton.pushMap_nil, List.length_nil, Nat.cast_zero, mul_zero] at h
    have ht : 0 ≤ total p := sum_nonneg fun x _ => hp x
    linarith only [ht, h, potential_le hp]
  have hl := le_csSup (show BddAbove X from ⟨_, hb⟩) hx
  have hh := csSup_le (show X.Nonempty from ⟨_, hx⟩) hb
  obtain ⟨z, ⟨p, hp, he⟩, hz⟩ :=
    exists_lt_of_lt_csSup (show X.Nonempty from ⟨_, hx⟩) (sub_lt_self _ hc)
  refine ⟨p, hp, ?_, ?_⟩
  · have h := he []
    rw [Automaton.pushMap_nil, List.length_nil, Nat.cast_zero, mul_zero] at h
    linarith only [hz, hl, h, potential_le hp]
  · intro q hq
    have hw : ∃ w : List α,
        100 * potential (A.pushMap w q) + c * w.length - total q < sSup X + c := by
      by_contra! h
      have ht : sSup X + c ∈ X := ⟨q, hq, h⟩
      linarith only [le_csSup (show BddAbove X from ⟨_, hb⟩) ht, hc]
    obtain ⟨w, hw⟩ := hw
    refine ⟨w, ?_, fun u => ?_⟩
    · linarith only [potential_nonneg (A.pushMap_nonneg hq w), hw, hh]
    · have h := he (u ++ w)
      rw [List.length_append, Nat.cast_add] at h
      linarith only [hw, h, hz]


variable {A : Automaton Q α} {p : Q → ℝ} {c ρ : ℝ} {L : ℕ}

/-- The barycenter of the sampled translates of `p`. -/
noncomputable def Probe.mix (P : Probe A p L ρ) (x : Q) : ℝ :=
  ∑ i, P.weight i * A.pushMap (P.word i) p x

lemma Probe.mix_nonneg (P : Probe A p L ρ) (hp : ∀ x, 0 ≤ p x) (x : Q) :
    0 ≤ P.mix x := sum_nonneg fun i _ =>
  mul_nonneg (P.nonneg i) (A.pushMap_nonneg hp (P.word i) x)

lemma Probe.total_mix (P : Probe A p L ρ) : total P.mix = total p := by
  unfold total mix
  rw [sum_comm]
  have he (i) : ∑ x, A.pushMap (P.word i) p x = total p := total_push _ _ _
  simp_rw [← Finset.mul_sum, he]
  rw [← Finset.sum_mul, P.unit, one_mul]
  rfl

lemma Probe.push_mix_eq (P : Probe A p L ρ) (w : List α) (j : Q) :
    A.pushMap w P.mix j = ∑ i, P.weight i * A.pushMap (P.word i ++ w) p j := by
  unfold mix
  rw [push_mix]
  simp_rw [Automaton.pushMap_append]

/-- Expected tangent gap at one output of a fixed suffix. -/
noncomputable def Probe.dispersion (P : Probe A p L ρ) (w : List α) (j : Q) : ℝ :=
  ∑ i, P.weight i * gap (A.pushMap (P.word i ++ w) p j) (A.pushMap w P.mix j)

lemma Probe.dispersion_nonneg (P : Probe A p L ρ) (hp : ∀ x, 0 ≤ p x)
    (w : List α) (j : Q) : 0 ≤ P.dispersion w j :=
  sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (gap_nonneg (A.pushMap_nonneg hp _ _))

lemma Probe.sum_dispersion (P : Probe A p L ρ) (hp : ∀ x, 0 ≤ p x) (w : List α) :
    ∑ j, P.dispersion w j = potential (A.pushMap w P.mix) -
      ∑ i, P.weight i * potential (A.pushMap (P.word i ++ w) p) := by
  have he (j) : P.dispersion w j = utility (A.pushMap w P.mix j) -
      ∑ i, P.weight i * utility (A.pushMap (P.word i ++ w) p j) :=
    gap_average P.weight _ P.unit (fun i => A.pushMap_nonneg hp _ _) (A.pushMap_nonneg
      (P.mix_nonneg hp) _ _) (P.push_mix_eq w j).symm
  simp_rw [he, sum_sub_distrib]
  unfold potential
  rw [sum_comm (f := fun j i => P.weight i * utility (A.pushMap (P.word i ++ w) p j))]
  simp_rw [Finset.mul_sum]

private lemma Anchor.compare_mix (H : Anchor A c p) (hc : 0 < c)
    (P : Probe A p L ρ) {q : Q → ℝ} (hq : ∀ x, 0 ≤ q x) :
    ∃ w : List α, c * w.length ≤ 100 * Fintype.card Q + c + total q ∧
      100 * (potential (A.pushMap w q) - potential (A.pushMap w P.mix) +
        ∑ j, P.dispersion w j) ≤ total q - total p + 3*c := by
  obtain ⟨w, hw, he⟩ := H.compare q hq
  refine ⟨w, hw, ?_⟩
  have hd := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (he (P.word i)) (P.nonneg i))
  have hl := mul_le_mul_of_nonneg_left P.cheap hc.le
  simp_rw [mul_add, mul_sub, mul_left_comm (P.weight _) 100,
    mul_left_comm (P.weight _) c, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, P.unit] at hd
  rw [P.sum_dispersion H.nonneg]
  linarith only [hd, hl]

/-- Add mass to selected coordinates before choosing the response.
The total expected loss to mixing and the sum of the utility gains
share the same small budget. -/
theorem Anchor.response (H : Anchor A c p) (hc : 0 < c) (P : Probe A p L ρ)
    (b : Q → ℝ) (hb : ∀ x, 0 ≤ b x) (ht : total b = 2*c) :
    ∃ w : List α, c * w.length ≤ 200 * Fintype.card Q + 4*c ∧
      100 * (∑ j, (utility (A.pushMap w P.mix j + A.pushMap w b j) -
        utility (A.pushMap w P.mix j) + P.dispersion w j)) ≤ 5*c := by
  have hq : total (fun x => P.mix x + b x) = total p + 2*c := by
    conv_rhs => rw [← P.total_mix, ← ht]
    exact sum_add_distrib
  obtain ⟨w, hw, he⟩ := H.compare_mix hc P
    (fun x => add_nonneg (P.mix_nonneg H.nonneg x) (hb x))
  rw [hq] at hw he
  refine ⟨w, by linarith only [hw, H.size], ?_⟩
  simp only [sum_add_distrib, sum_sub_distrib]
  unfold potential at he
  simp_rw [push_add] at he
  linarith only [he]

end TruthMines.Results.SubcubicSynchronization
