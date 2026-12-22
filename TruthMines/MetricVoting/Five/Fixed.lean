module

public import TruthMines.MetricVoting.Five.Rows
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equations at a rigid row

Keep all coordinate ties and all ties for the largest drop on each ballot.
Every sufficiently small perturbation preserving these ties and the zero
coordinates keeps a common minimizer of each suffix and a common maximizing
pair for each ballot. Thus at a rigid row the only such directions are scalings.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset Filter Topology

abbrev Equation := (C × C) × (C × C)

def Holds (e : Equation) (x : C → ℝ) : Prop :=
  x e.1.1 - x e.1.2 = x e.2.1 - x e.2.2

def Maximal (r : C → ℕ) (x : C → ℝ) (i j : C) : Prop :=
  r i ≤ r j ∧ x i - x j = drop r x

def Active {V : Type} (P : V → C → ℕ) (x : C → ℝ) (e : Equation) : Prop :=
  (x e.1.1 = x e.1.2 ∧ e.2.1 = e.2.2) ∨
    ∃ v, Maximal (P v) x e.1.1 e.1.2 ∧ Maximal (P v) x e.2.1 e.2.2

variable {V : Type} {P : V → C → ℕ} {x y : C → ℝ}

theorem Active.holds {e : Equation} (h : Active P x e) : Holds e x := by
  rcases h with ⟨h₁,h₂⟩ | ⟨v,h₁,h₂⟩
  · simp [Holds,h₁,h₂]
  exact h₁.2.trans h₂.2.symm

private theorem attain_suffix (r : C → ℕ) (x : C → ℝ) (j : C) :
    ∃ i, r j ≤ r i ∧ suffix r x j = x i := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf'
    (s := univ.filter fun k => r j ≤ r k) ⟨j,by simp⟩ x
  exact ⟨i,(mem_filter.mp hi).2,he⟩

private theorem attain_drop (r : C → ℕ) (x : C → ℝ) :
    ∃ i j, Maximal r x i j := by
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun a => x a - suffix r x a)
  obtain ⟨j,hj,h⟩ := attain_suffix r x i
  exact ⟨i,j,hj,by rw [← h]; exact he.symm⟩

private def Stable (P : V → C → ℕ) (x z : C → ℝ) : Prop :=
  (∀ i j, x i ≤ x j → z i ≤ z j) ∧
  ∀ v i j a b, Maximal (P v) x i j → P v a ≤ P v b → z a - z b ≤ z i - z j

variable [Fintype V]

private theorem stable_near (hy : ∀ e, Active P x e → Holds e y) :
    ∀ᶠ t : ℝ in 𝓝 0, Stable P x (fun i => x i + t * y i) := by
  have ct (i : C) : Tendsto (fun t : ℝ => x i + t * y i) (𝓝 0) (𝓝 (x i)) := by
    simpa using! (continuous_const.add (continuous_id.mul (continuous_const (y := y i))) :
      Continuous (fun t : ℝ => x i + t * y i)).continuousAt (x := 0) |>.tendsto
  refine Filter.Eventually.and ?_ ?_
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : x i ≤ x j
    · rcases h.eq_or_lt with he | hl
      · have he' : y i = y j := by
          simpa [Holds,sub_eq_zero] using hy ((i,j),(i,i)) (.inl ⟨he,rfl⟩)
        exact Eventually.of_forall fun _ _ => by simp only [he,he',le_refl]
      exact ((ct i).eventually_lt (ct j) hl).mono fun _ ht _ => ht.le
    exact Eventually.of_forall fun _ hn => (h hn).elim
  refine eventually_all.mpr fun v => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  by_cases h : Maximal (P v) x i j ∧ P v a ≤ P v b
  · have hb := diff_le_drop x h.2
    rcases hb.eq_or_lt with he | hl
    · have he' : y a - y b = y i - y j :=
        hy ((a,b),(i,j)) (.inr ⟨v,⟨h.2,he⟩,h.1⟩)
      exact Eventually.of_forall fun t _ _ => by
        linarith only [h.1.2,he,congrArg (t * ·) he']
    exact (((ct a).sub (ct b)).eventually_lt ((ct i).sub (ct j))
      (hl.trans_eq h.1.2.symm)).mono fun _ ht _ _ => ht.le
  exact Eventually.of_forall fun _ hi ha => (h ⟨hi,ha⟩).elim

private theorem zero_direction (hx : Normalized x) (hr : Rigid P x)
    (hz : ∀ i, x i = 0 → y i = 0) (ht : ∀ e, Active P x e → Holds e y)
    (hs : ∑ i, y i = 0) : ∀ i, y i = 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (stable_near ht)
  let t := ε/2
  have hp : 0 < t := half_pos hε
  let z (s : ℝ) (i : C) := x i + s*y i
  have h₁ : Stable P x (z t) := he (by rw [Real.dist_eq,sub_zero,abs_of_pos hp]; exact half_lt_self hε)
  have h₂ : Stable P x (z (-t)) := he (by
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hp]
    exact half_lt_self hε)
  have hn (s : ℝ) (h : Stable P x (z s)) : Normalized (z s) := by
    obtain ⟨a,ha⟩ := hx.2.1
    have h0 : z s a = 0 := by simp [z,ha,hz a ha]
    refine ⟨fun i => h0 ▸ h.1 a i (ha.trans_le (hx.1 i)),⟨a,h0⟩,?_⟩
    simp [z,sum_add_distrib,← mul_sum,hs,hx.2.2]
  have hm (i) : z t i + z (-t) i = 2*x i := by unfold z; ring
  have hlow (v j) : suffix (P v) (z t) j + suffix (P v) (z (-t)) j = 2*suffix (P v) x j := by
    obtain ⟨i,hi,he⟩ := attain_suffix (P v) x j
    have hh (s) (h : Stable P x (z s)) : suffix (P v) (z s) j = z s i :=
      le_antisymm (suffix_le _ hi) (le_suffix fun k hk =>
        h.1 i k (he.symm.trans_le (suffix_le _ hk)))
    rw [hh t h₁,hh (-t) h₂,he,hm]
  have hdrop (v) : drop (P v) (z t) + drop (P v) (z (-t)) = 2*drop (P v) x := by
    obtain ⟨i,j,hij⟩ := attain_drop (P v) x
    have hh (s) (h : Stable P x (z s)) : drop (P v) (z s) = z s i - z s j :=
      le_antisymm (drop_le fun a b hab => h.2 v i j a b hij hab) (diff_le_drop _ hij.1)
    rw [hh t h₁,hh (-t) h₂,sub_add_sub_comm,hm,hm,← mul_sub,hij.2]
  have eq := hr _ _ (hn _ h₁) (hn _ h₂) hm hlow hdrop
  intro i
  apply (mul_eq_zero.mp (show t * y i = 0 from ?_)).resolve_left hp.ne'
  have hi := congrFun eq i
  unfold z at hi
  linarith

theorem determined (hx : Normalized x) (hr : Rigid P x)
    (hz : ∀ i, x i = 0 → y i = 0) (ht : ∀ e, Active P x e → Holds e y) :
    ∀ i, y i = (∑ j, y j) * x i := by
  let z (i) := y i - (∑ j, y j) * x i
  have hs : ∑ i, z i = 0 := by simp [z,sum_sub_distrib,← mul_sum,hx.2.2]
  have he (e) (h : Active P x e) : Holds e z := by
    unfold Holds z
    have hh := ht e h
    have hh' := h.holds
    unfold Holds at hh hh'
    linarith only [hh,congrArg ((∑ j, y j) * ·) hh']
  exact fun i => sub_eq_zero.mp (zero_direction (y := z) hx hr
    (fun j hj => by simp [z,hj,hz j hj]) he hs i)

end TruthMines.MetricVoting.Five
