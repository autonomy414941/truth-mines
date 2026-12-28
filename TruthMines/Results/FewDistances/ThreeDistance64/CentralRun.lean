module

public import TruthMines.Results.FewDistances.ThreeDistance64.AngularArithmetic
public import Mathlib.Tactic

/-! # Exact credit counting for a geometric central run -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- A finite run carries the lower comparison estimate on every gap. -/
inductive CentralRun : ℝ → List Bool → ℝ → Prop
  | empty (u : ℝ) : CentralRun u [] u
  | extend {u v w : ℝ} {strong : Bool} {tags : List Bool} :
      centralUpdate strong u ≤ v → CentralRun v tags w → CentralRun u (strong :: tags) w

private theorem centralFold_mono (tags : List Bool) :
    Monotone (tags.foldl (fun v strong => centralUpdate strong v)) := by
  induction tags with
  | nil => exact monotone_id
  | cons tag rest ih =>
    intro u v huv
    exact ih (centralUpdate_mono tag huv)

theorem CentralRun.lower {u w : ℝ} {tags : List Bool} (h : CentralRun u tags w) :
    tags.foldl (fun v strong => centralUpdate strong v) u ≤ w := by
  induction h with
  | empty => exact le_rfl
  | @extend u v w strong tags hstep htail ih =>
    change tags.foldl (fun v strong => centralUpdate strong v) (centralUpdate strong u) ≤ w
    exact (centralFold_mono tags hstep).trans ih

/-- Weak comparisons from the original geometry dominate the verified
credit updates. -/
theorem centralUpdate_le_original_weak {u : ℝ} (hu : 0 ≤ u) :
    centralUpdate false u ≤ (241/200)*u := by
  change (71/59:ℝ)*u ≤ _
  exact mul_le_mul_of_nonneg_right (by norm_num) hu

/-- At the post-initial value u ≥ 1, the two original alternatives
dominate the strong credit update. -/
theorem centralUpdate_le_original_strong {u : ℝ} (hu : 1 ≤ u) :
    centralUpdate true u ≤ min (1+(91/50)*(u-1)) (u+31/20) := by
  change min (1+(107/59:ℝ)*(u-1)) (u+972/649) ≤ _
  apply min_le_min
  · have h : (107/59:ℝ) ≤ 91/50 := by norm_num
    have H := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu)
    linarith only [H]
  · linarith

/-- The first five weak comparisons supply the exact seed for the
credit bound, with the original geometric constants. -/
theorem central_seed_after_five {x₀ x₁ x₂ x₃ x₄ x₅ : ℝ}
    (h₀ : 0 ≤ x₀) (h₁ : x₀+41/200 ≤ x₁) (h₂ : x₁+41/200 ≤ x₂)
    (h₃ : x₂+41/200 ≤ x₃) (h₄ : (241/200)*(x₃+1/2) ≤ x₄+1/2)
    (h₅ : (241/200)*(x₄+1/2) ≤ x₅+1/2) :
    (16076:ℝ)/10000 ≤ x₅+1/2 := by
  linarith

/-- Count the comparisons which are not local-local. -/
def centralWeakCount : List Bool → ℕ
  | [] => 0
  | tag::tags => (if tag then 0 else 1) + centralWeakCount tags

theorem central_fold_credit_add_weak (tags : List Bool) (k : ℕ) :
    tags.foldl (fun j strong => j+centralCost strong) k + centralWeakCount tags =
      k + 2*tags.length := by
  induction tags generalizing k with
  | nil => simp [centralWeakCount]
  | cons tag tags ih =>
    have h := ih (k+centralCost tag)
    cases tag <;> simp [centralWeakCount,centralCost] at h ⊢ <;> omega

/-- The post-initial interval cannot have four plus k gaps with at most
twice k weak gaps. No artificial assignment of exactly twice k gaps is needed. -/
theorem CentralRun.not_many_gaps {u w : ℝ} {tags : List Bool} (h : CentralRun u tags w)
    (hu : (16076:ℝ)/10000 ≤ u) (hw : w ≤ 35/6) {k : ℕ}
    (hweak : centralWeakCount tags ≤ 2*k) (hlen : 4+k ≤ tags.length) :
    False := by
  have hcost := central_foldl_credit_lt_eight tags u hu (h.lower.trans hw)
  have hid := central_fold_credit_add_weak tags 0
  omega

/-- Gap flags are true exactly when the adjoining edges are both local. -/
def neighborLocalFlags : List Bool → List Bool
  | a::b::tail => (a && b)::neighborLocalFlags (b::tail)
  | _ => []

private def firstCross : List Bool → ℕ
  | false::_ => 1
  | _ => 0

/-- Every cross edge accounts for at most two weak neighboring gaps.
The initial-edge charge avoids a separate endpoint case. -/
private theorem neighbor_weak_count_with_initial :
    ∀ flags : List Bool, centralWeakCount (neighborLocalFlags flags) + firstCross flags ≤
      2*centralWeakCount flags
  | [] => by simp [neighborLocalFlags,firstCross,centralWeakCount]
  | [a] => by cases a <;> simp [neighborLocalFlags,firstCross,centralWeakCount]
  | a::b::tail => by
    have h := neighbor_weak_count_with_initial (b::tail)
    cases a <;> cases b <;> simp [neighborLocalFlags,firstCross,centralWeakCount] at h ⊢ <;> omega

theorem neighbor_weak_count (flags : List Bool) :
    centralWeakCount (neighborLocalFlags flags) ≤ 2*centralWeakCount flags :=
  (Nat.le_add_right _ _).trans (neighbor_weak_count_with_initial flags)

end TruthMines.FewDistances.ThreeDistance64
