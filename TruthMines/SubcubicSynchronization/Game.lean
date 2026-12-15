import TruthMines.SubcubicSynchronization.Potential
import Mathlib.Topology.Sion

/-!
# An exact game on words and masses

For the same utility used in `Potential`, the minimizing player mixes
words. There are finitely many relevant actions by shortest representatives,
without bounding the alphabet. Sion's minimax theorem then gives one
distribution of replies controlling all changes to the starting mass.
The box used for compactness leaves room to increase any one mass.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]

/-- Utility after transport, with a price per letter and per unit of mass. -/
noncomputable def score (A : Automaton Q α) (c : ℝ) (p : Q → ℝ) (w : List α) : ℝ :=
  100 * potential (push A p w) + c * w.length - total p

private lemma utility_concave {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    a * utility x + b * utility y ≤ utility (a*x + b*y) := by
  let z := a*x + b*y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have eg : a * gap x z + b * gap y z = utility z - (a*utility x + b*utility y) := by
    rw [gap_identity hx hz, gap_identity hy hz]
    have h : a*(x-z) + b*(y-z) = 0 := by
      have hz' : a*x+b*y-z = 0 := by unfold z; ring
      linear_combination -z * he + hz'
    linear_combination utility z * he + ((1+z)^2)⁻¹ * h
  exact sub_nonneg.mp (eg ▸ add_nonneg (mul_nonneg ha (gap_nonneg hx))
    (mul_nonneg hb (gap_nonneg hy)) : 0 ≤ utility z - (a*utility x + b*utility y))

private lemma score_concave (A : Automaton Q α) (c : ℝ) (w : List α) {p q : Q → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    a * score A c p w + b * score A c q w ≤ score A c (a • p + b • q) w := by
  have hpq (j : Q) : push A (a • p + b • q) w j =
      a * push A p w j + b * push A q w j := by
    simp only [push, Finset.mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun x _ => by split <;> simp
  have ht : total (a • p + b • q) = a * total p + b * total q := by
    simp [total, sum_add_distrib, ← Finset.mul_sum]
  have hu : a * potential (push A p w) + b * potential (push A q w) ≤
      potential (push A (a • p + b • q) w) := by
    simp only [potential, Finset.mul_sum, ← sum_add_distrib, hpq]
    exact sum_le_sum fun j _ =>
      utility_concave (push_nonneg hp A w j) (push_nonneg hq A w j) ha hb he
  unfold score
  rw [ht]
  linear_combination 100 * hu + (c * w.length) * he

private lemma score_continuous (A : Automaton Q α) (c : ℝ) (w : List α) (g : Q → ℝ) :
    ContinuousOn (fun p => score A c p w) (Set.Icc 0 g) := by
  have h (j : Q) : Continuous (fun p => push A p w j) := by
    unfold push
    apply continuous_finsetSum
    intro x _
    by_cases he : A.eval x w = j <;> simp only [he, ite_true, ite_false] <;> fun_prop
  unfold score potential total
  refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_)
    continuousOn_const) (by fun_prop)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  exact (h j).continuousOn.div (continuousOn_const.add (h j).continuousOn)
    (fun p hp => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (push_nonneg hp.1 A w j)))

private lemma saddle [Nonempty I] (A : Automaton Q α) (c : ℝ) (r : I → List α)
    (g : Q → ℝ) (hg : 0 ≤ g) :
    ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∃ p ∈ Set.Icc (0 : Q → ℝ) g,
      ∀ q ∈ Set.Icc (0 : Q → ℝ) g, ∀ i, (∑ l, μ l * score A c q (r l)) ≤ score A c p (r i) := by
  classical
  let X := {μ : I → ℝ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}
  let Y := Set.Icc (0 : Q → ℝ) g
  let f (μ : I → ℝ) (p : Q → ℝ) := ∑ i, μ i * score A c p (r i)
  let e (i : I) := fun j => if i = j then (1:ℝ) else 0
  have he (i) : e i ∈ X := by
    refine ⟨fun j => ?_, by simp [e]⟩
    simp only [e]
    split <;> simp
  have cx : Convex ℝ X := by
    intro μ hμ ν hν a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hμ.1 i)) (mul_nonneg hb (hν.1 i)), ?_⟩
    simp [sum_add_distrib, ← Finset.mul_sum, hμ.2, hν.2, hab]
  have cy : Convex ℝ Y := convex_Icc _ _
  have hx (p : Q → ℝ) (_ : p ∈ Y) : ConvexOn ℝ X (fun μ => f μ p) := by
    refine ⟨cx, fun μ _ ν _ a b _ _ _ => le_of_eq ?_⟩
    simp [f, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
  have hy (μ : I → ℝ) (hμ : μ ∈ X) : ConcaveOn ℝ Y (fun p => f μ p) := by
    refine ⟨cy, fun p hp q hq a b ha hb he => ?_⟩
    simp only [f, smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    exact mul_le_mul_of_nonneg_left (score_concave A c _ hp.1 hq.1 ha hb he) (hμ.1 i)
  have hcx (p : Q → ℝ) (_ : p ∈ Y) : Continuous (fun μ => f μ p) := by
    unfold f
    fun_prop
  have hcy (μ : I → ℝ) (_ : μ ∈ X) : ContinuousOn (fun p => f μ p) Y :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (score_continuous A c (r i) g)
  obtain ⟨μ, hm, p, hp, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    (show X.Nonempty from ⟨_, he (Classical.arbitrary I)⟩) cx isCompact_weights
    (fun y hy => (hcx y hy).continuousOn.lowerSemicontinuousOn)
    (fun y h => (hx y h).quasiconvexOn)
    cy (Set.nonempty_Icc.mpr hg) isCompact_Icc
    (fun x h => (hcy x h).upperSemicontinuousOn) (fun x h => (hy x h).quasiconcaveOn)
  exact ⟨μ,hm.1,hm.2,p,hp,fun q hq i => by simpa [f,e,ite_mul] using hs _ (he i) q hq⟩


/-- The expected score against the mixed reply is no greater than the
score of the chosen row against any single word. -/
structure Game (A : Automaton Q α) (c : ℝ) where
  mass : Q → ℝ
  word : (Q → Q) → List α
  weight : (Q → Q) → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  size : total mass ≤ 100 * Fintype.card Q
  positive : ∀ i, 0 ≤ weight i
  unit : ∑ i, weight i = 1
  optimal : ∀ q : Q → ℝ, (∀ x, 0 ≤ q x) → total q ≤ 100 * Fintype.card Q + 1 →
    ∀ w, (∑ i, weight i * score A c q (word i)) ≤ score A c mass w

theorem exists_game (A : Automaton Q α) {c : ℝ} (hc : 0 ≤ c) : Nonempty (Game A c) := by
  let _ : Nonempty (Q → Q) := ⟨id⟩
  obtain ⟨r, hr⟩ := shortestRepresentatives A
  let g : Q → ℝ := fun _ => 100 * Fintype.card Q + 1
  have hg : 0 ≤ g := fun x => by change 0 ≤ _; unfold g; positivity
  obtain ⟨μ, hm, hu, p, hp, hs⟩ := saddle A c r g hg
  have hh (q) (hq : q ∈ Set.Icc (0 : Q → ℝ) g) (w : List α) :
      ∑ i, μ i * score A c q (r i) ≤ score A c p w := by
    obtain ⟨i, hi, he⟩ := hr w
    have ep : push A p (r i) = push A p w := by
      ext j
      simp only [push, he]
    apply (hs q hq i).trans
    unfold score
    rw [ep]
    gcongr
  refine ⟨⟨p, r, μ, hp.1, ?_, hm, hu, fun q hl hq => hh q ⟨hl, fun x => ?_⟩⟩⟩
  · have h := hh 0 (Set.left_mem_Icc.mpr hg) []
    have hn : 0 ≤ ∑ i, μ i * score A c 0 (r i) := by
      refine sum_nonneg fun i _ => mul_nonneg (hm i) ?_
      have ht : total (0 : Q → ℝ) = 0 := by simp [total]
      rw [score, ht, sub_zero]
      have := potential_nonneg (push_nonneg (p := (0 : Q → ℝ)) (fun _ => le_rfl) A (r i))
      positivity
    simp only [score, push_nil, List.length_nil, Nat.cast_zero, mul_zero] at h hn
    linarith only [hn, h, potential_le hp.1]
  · exact (single_le_sum (f := q) (fun y _ => hl y) (mem_univ x)).trans hq

namespace Game

variable {A : Automaton Q α} {c : ℝ}

noncomputable def expected (D : Game A c) (q : Q → ℝ) :=
  ∑ i, D.weight i * score A c q (D.word i)

lemma maximum (D : Game A c) (q : Q → ℝ) (hq : ∀ x, 0 ≤ q x)
    (ht : total q ≤ 100 * Fintype.card Q + 1) :
    D.expected q ≤ D.expected D.mass := by
  calc
    _ = ∑ i, D.weight i * D.expected q := by rw [← Finset.sum_mul, D.unit, one_mul]
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (D.optimal q hq ht (D.word i)) (D.positive i)

lemma minimum (D : Game A c) (w : List α) :
    D.expected D.mass ≤ score A c D.mass w :=
  D.optimal _ D.nonneg (D.size.trans (by linarith)) w

lemma shift (D : Game A c) (u : List α) :
    D.expected D.mass - D.expected (push A D.mass u) ≤ c * u.length := by
  have h (i) : D.expected D.mass ≤ score A c (push A D.mass u) (D.word i) + c * u.length := by
    have he := D.minimum (u ++ D.word i)
    simp only [score, push_append, total_push, List.length_append, Nat.cast_add] at he ⊢
    linarith only [he]
  have he := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (D.positive i))
  simp only [mul_add (D.weight _), sum_add_distrib, ← Finset.sum_mul, D.unit, one_mul] at he
  exact sub_le_iff_le_add'.mpr he

end Game

end TruthMines.SubcubicSynchronization
