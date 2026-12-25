module

public import TruthMines.Results.TotallyRealFiniteFold.Embeddings

/-!
# Balancing by unit squares

Minimizing the trace in a unit-square orbit suffices to balance the
embeddings. All constants here depend only on the ground field.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Nonnegative at every real place. -/
def Nonneg (x : 𝓞 K) : Prop := ∀ v, 0 ≤ ev v x

/-- Positive at every real place. -/
def Positive (x : 𝓞 K) : Prop := ∀ v, 0 < ev v x

lemma Nonneg.positive {x : 𝓞 K} (h : Nonneg x) (hx : x ≠ 0) : Positive x := by
  intro v
  exact lt_of_le_of_ne (h v) ((map_ne_zero_iff (ev v) (ev_injective v)).mpr hx).symm

omit [NumberField K] in
lemma Positive.nonneg {x : 𝓞 K} (h : Positive x) : Nonneg x := fun v => (h v).le

lemma Positive.scale {x : 𝓞 K} (h : Positive x) (u : (𝓞 K)ˣ) : Positive (u.val ^ 2 * x) := by
  intro v
  rw [map_mul, map_pow]
  exact mul_pos (sq_pos_of_ne_zero ((map_ne_zero_iff (ev v) (ev_injective v)).mpr u.ne_zero)) (h v)

def mass (x : 𝓞 K) : ℝ := ∑ v, ev v x

lemma Nonneg.le_mass {x : 𝓞 K} (h : Nonneg x) (v : InfinitePlace K) :
    ev v x ≤ mass x :=
  Finset.single_le_sum (f := fun w => ev w x) (fun w _ => h w) (Finset.mem_univ v)

lemma minimum_mass {x : 𝓞 K} (hx : Positive x) :
    ∃ u : (𝓞 K)ˣ, ∀ w : (𝓞 K)ˣ, mass (u.val ^ 2 * x) ≤ mass (w.val ^ 2 * (u.val ^ 2 * x)) := by
  let S : Set (𝓞 K) := {y | (∃ u : (𝓞 K)ˣ, y = u.val ^ 2 * x) ∧ mass y ≤ mass x}
  have h : S.Finite := by
    refine (finite_box K (mass x)).subset ?_
    rintro y ⟨⟨u, rfl⟩, hy⟩ v
    rw [abs_of_pos (hx.scale u v)]
    exact ((hx.scale u).nonneg.le_mass v).trans hy
  obtain ⟨y, ⟨⟨u, rfl⟩, hy⟩, hmin⟩ :=
    Set.exists_min_image S mass h ⟨x, ⟨1, by simp⟩, le_rfl⟩
  refine ⟨u, fun w => ?_⟩
  rcases le_total (mass x) (mass (w.val ^ 2 * (u.val ^ 2 * x))) with hl | hl
  · exact hy.trans hl
  · exact hmin _ ⟨⟨w * u, by rw [Units.val_mul, mul_pow, mul_assoc]⟩, hl⟩

/-- A unit square makes the ratio of any two places bounded independently
of the positive element. -/
theorem balance (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : 𝓞 K, Positive x →
      ∃ u : (𝓞 K)ˣ, ∀ v w, ev v (u.val ^ 2 * x) ≤ C * ev w (u.val ^ 2 * x) := by
  classical
  choose r _ hr using (contracting_unit (K := K))
  obtain ⟨D, hd, hb⟩ := upper (fun w => ev w (r w).val ^ 2)
  refine ⟨2 * D, by linarith, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := minimum_mass hx
  let y := u.val ^ 2 * x
  have hy : Positive y := hx.scale u
  refine ⟨u, fun v w => ?_⟩
  have he (i : InfinitePlace K) :
      ev i ((r w).val ^ 2 * y) ≤ ev i y / 2 + if i = w then D * ev w y else 0 := by
    rw [map_mul, map_pow]
    by_cases h : i = w
    · subst i
      rw [ite_eq_left rfl]
      have hp := hy w
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right (hb w) hp.le)
    · rw [ite_eq_right h, add_zero, div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ (hy i).le
      rw [← sq_abs]
      nlinarith [abs_nonneg (ev i (r w).val), hr w i h]
  have hmass : mass y ≤ mass y / 2 + D * ev w y := by
    apply (hu (r w)).trans
    unfold mass
    simpa only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  change ev v y ≤ 2 * D * ev w y
  linarith [hy.nonneg.le_mass v]

end TruthMines.Results.TotallyRealFiniteFold
