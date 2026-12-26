module

public import TruthMines.Results.CliqueFreeFractional.Moments

/-!
# A marginal target with penalties for earlier neighbors and triangles
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

variable {f : V → ℕ} {a c : ℝ} {m : ℕ}

/-- The parameter c prices triangles whose last vertex is y. -/
def target (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (a : ℝ) (d : ℕ) (c : ℝ)
    (y : V) : ℝ :=
  (a/d) * (2 - (1/d) * degree G f S y - (c/(d:ℝ)^2) * triangles G f S y)

theorem target_mono (G : SimpleGraph V) (f : V → ℕ) (sub : T ⊆ S) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (d : ℕ) (y : V) : target G f S a d c y ≤ target G f T a d c y := by
  unfold target
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (degree_mono G f sub y) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (triangles_mono G f sub y) (by positivity))) (by positivity)

theorem target_nonpos (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (big : 2*d < #(back G f S y)) : target G f S a d c y ≤ 0 := by
  have he : 2 ≤ 1/(d:ℝ) * degree G f S y := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    unfold degree
    exact_mod_cast big.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((sub_nonpos.mpr he).trans
      (mul_nonneg (by positivity) (triangles_nn G f S y))))

/-- An induced subgraph suffices if all omitted vertices have
nonpositive targets. -/
theorem Achieves.extend {b b' : V → ℝ} (h : Achieves G T b) (sub : T ⊆ S)
    (le : ∀ x ∈ T, b' x ≤ b x) (neg : ∀ x ∈ S, x ∉ T → b' x ≤ 0) : Achieves G S b' := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L.map id (fun _ hi => ⟨hi.1.trans sub,hi.2⟩), fun x hx => ?_⟩
  by_cases e : x ∈ T
  · exact (le x e).trans (hL x e)
  exact (neg x hx e).trans (L.nn fun _ _ => hit_nn _ _)

/-- We need groups of bounded degeneracy only on the part with a
positive target. -/
theorem truncate (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (solve : ∀ T ⊆ S, Bound G f T (2*d) → Achieves G T (target G f T a d c)) :
    Achieves G S (target G f S a d c) := by
  let T := S.filter fun y => #(back G f S y) ≤ 2*d
  have sub : T ⊆ S := filter_subset _ _
  have bound : Bound G f T (2*d) := fun y hy =>
    (card_le_card (back_mono G f sub y)).trans (mem_filter.mp hy).2
  apply (solve T sub bound).extend sub (fun y _ => target_mono _ _ sub ha hc _ y)
  intro x hx n
  exact target_nonpos ha hc hd (lt_of_not_ge fun le => n (mem_filter.mpr ⟨hx,le⟩))

variable {L : Law (Inside S)} {q : ℝ}

/-- The degree discount in the smaller graph reduces the triangle
coefficient by qd when transferred back to the original graph. -/
theorem Trial.transfer (t : Trial G f S ((m:ℝ)/d) q L)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d) (hm : 0 < m) (hy : y ∈ S) :
    target G f S a d (c-q*d) y ≤
      L.E (fun T => hit y T * target G f T a m c y) := by
  have rewrite (T : Finset V) :
      hit y T * target G f T a m c y =
        (a/m) * (2 * hit y T - (1/(m:ℝ)) * (hit y T * degree G f T y) -
          (c/(m:ℝ)^2) * (hit y T * triangles G f T y)) := by
    unfold target
    ring
  simp only [rewrite, L.mul, L.sub, t.single _ hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (t.degree_avg hy) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (t.triangle_avg hy) (by positivity))) (by positivity))
  apply le_of_eq
  unfold target
  field_simp
  ring

end TruthMines.Results.CliqueFreeFractional
