module

public import TruthMines.Results.HadamardCeiling.Averaging
public import TruthMines.Results.HadamardCeiling.Clipping
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
Keep an upper bound for each length profile, with a specified mean
and a bound on its variance. A translation coupling averages the
means. An identity coupling in a mixing step shrinks the variance.
-/

variable {X A U : Type} [MetricSpace X] [AddCommGroup A] [Fintype A]
  [AddCommGroup U] [Fintype U]

def profile (f : A → X) (a x : A) := dist (f x) (f (x+a))

def price (f : A → X) (a : A) := 𝔼 x, profile f a x

theorem price_nn (f : A → X) (a : A) : 0 ≤ price f a := expect_nonneg fun _ _ => dist_nonneg

/-- Domination by a function with mean c and variance at most v. -/
def Covered (f : A → X) (a : A) (c v : ℝ) : Prop :=
  ∃ w : A → ℝ, (𝔼 x, w x) = 0 ∧ (𝔼 x, w x ^ 2) ≤ v ∧
    ∀ x, profile f a x ≤ c + w x

theorem Covered.start {f : A → X} {D : ℝ} (hd : ∀ x y, dist (f x) (f y) ≤ D) (a : A) :
    Covered f a (price f a) (D^2) := by
  refine ⟨fun x => profile f a x - price f a, ?_, ?_, fun x => by linarith⟩
  · rw [expect_sub_distrib, Fintype.expect_const]; exact sub_self _
  · rw [mean_dev]
    have q : (𝔼 x, profile f a x ^ 2) ≤ D^2 :=
      (mean_le fun x => pow_le_pow_left₀ dist_nonneg (hd x (x+a)) 2).trans_eq
        (Fintype.expect_const _)
    unfold price
    linarith [sq_nonneg (𝔼 x, profile f a x)]

theorem Covered.finish {f : A → X} {a : A} {c v : ℝ} (h : Covered f a c v) :
    (𝔼 x, dist (f x) (f (x+a)) ^ 2) ≤ c^2 + v := by
  obtain ⟨w, hw, hv, he⟩ := h
  have ht (x) : dist (f x) (f (x+a)) ^ 2 ≤ (w x - (-c)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (by rw [sub_neg_eq_add, add_comm (w x)]; exact he x) 2
  refine (mean_le ht).trans ?_
  rw [mean_dev, hw]
  linarith

def smear (M : (U → X) → X) (G : U → A) (f : A → X) (x : A) :=
  M (fun u => f (x+G u))

variable {M : (U → X) → X} {G : U → A} {f : A → X}

theorem smear_motion (hM : Means M) (G : U → A) (f : A → X) :
    motion f (smear M G f) ≤ toll G f := by
  unfold toll motion smear
  rw [expect_comm]
  refine mean_le fun x => ?_
  simpa only [hM.1] using hM.zero (fun _ => f x) (fun u => f (x+G u))

omit [Fintype A] in
theorem smear_main (hM : Means M) (a : A) (t : U)
    (d : U → A) (he : ∀ u, a + G (u+t) = G u + d u) (x : A) :
    profile (smear M G f) a x ≤ 𝔼 u, profile f (d u) (x+G u) := by
  have h := hM.2 (fun u => f (x+G u)) (fun u => f (x+a+G u)) t
  simpa only [profile, smear, add_assoc, he] using h

omit [Fintype A] in
theorem smear_same (hM : Means M) (G : U → A) (f : A → X) (a x : A) :
    profile (smear M G f) a x ≤ walk G (profile f a) x :=
  smear_main hM a 0 (fun _ => a) (by intro u; rw [add_zero, add_comm]) x

theorem smear_price (hM : Means M) (G : U → A) (f : A → X) (a : A) :
    price (smear M G f) a ≤ price f a :=
  (mean_le (smear_same hM G f a)).trans (le_of_eq (walk_mean G (profile f a)))

theorem Covered.mix (hM : Means M) (hm : Mixes G) {a : A} {c v : ℝ}
    (h : Covered f a c v) : Covered (smear M G f) a c (v/2) := by
  obtain ⟨w, hw, hv, he⟩ := h
  refine ⟨walk G w, (walk_mean _ _).trans hw, ?_, fun x => ?_⟩
  · have t := hm w
    rw [hw] at t
    linarith
  · refine (smear_same hM G f a x).trans ?_
    simpa only [expect_add_distrib, Fintype.expect_const, walk] using mean_le fun u => he (x+G u)

theorem smear_shift (hM : Means M) (a : A) (t : U)
    (d : U → A) (he : ∀ u, a + G (u+t) = G u + d u)
    (c : U → ℝ) {v : ℝ} (hc : ∀ u, Covered f (d u) (c u) v) :
    Covered (smear M G f) a (𝔼 u, c u) v := by
  unfold Covered at hc
  choose w hw hv hp using hc
  refine ⟨fun x => 𝔼 u, w u (x+G u), ?_, ?_, fun x => ?_⟩
  · rw [expect_comm]
    simp only [shift_right _ (w _), hw, Fintype.expect_const]
  · refine (mean_le fun x => sq_mean fun u => w u (x+G u)).trans ?_
    rw [expect_comm]
    refine (mean_le fun u => ?_).trans_eq (Fintype.expect_const v)
    rw [shift_right (G u) (fun x => w u x ^ 2)]
    exact hv u
  · refine (smear_main hM a t d he x).trans ?_
    rw [← expect_add_distrib]
    exact mean_le fun u => hp u (x+G u)

theorem toll_mono {g : A → X} {V : Type} [Fintype V]
    (h : ∀ a, price f a ≤ price g a) (H : V → A) : toll H f ≤ toll H g :=
  mean_le fun u => h (H u)

theorem relax (hM : Means M) (hm : Mixes G) {D : ℝ}
    (hd : ∀ x y, dist (f x) (f y) ≤ D) (t : ℕ) :
    ∃ g : A → X, motion f g ≤ (t:ℝ)*toll G f ∧
      (∀ a, price g a ≤ price f a) ∧ ∀ a, Covered g a (price f a) (D^2 / 2^t) := by
  induction t with
  | zero =>
    refine ⟨f, by simp [motion], fun _ => le_rfl, fun a => ?_⟩
    simpa using Covered.start hd a
  | succ t ih =>
    obtain ⟨g, hg, hp, hc⟩ := ih
    refine ⟨smear M G g, ?_, fun a => (smear_price hM G g a).trans (hp a), fun a => ?_⟩
    · refine (motion_triangle f g _).trans ?_
      push_cast
      linarith [(smear_motion hM G g).trans (toll_mono hp G)]
    · rw [show D^2 / (2:ℝ)^(t+1) = D^2 / (2:ℝ)^t / 2 by rw [pow_succ]; ring]
      exact (hc a).mix hM hm


end TruthMines.Results.HadamardCeiling
