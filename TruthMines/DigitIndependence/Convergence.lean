module

public import TruthMines.DigitIndependence.Rational

/-!
# Limits in the field of sequences
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling] {x y : Limit} {u t : ℕ → Limit} {r : ℝ}

def Converges (u : ℕ → Limit) (x : Limit) := ∀ r : ℝ, ∀ᶠ j in atTop, Small r (u j - x)

theorem Converges.const (x : Limit) : Converges (fun _ => x) x :=
  fun _ => .of_forall fun _ => by rw [sub_self]; exact Small.zero _

theorem Converges.add (h : Converges u x) (h' : Converges t y) :
    Converges (fun j => u j + t j) (x+y) := by
  intro r
  filter_upwards [h r,h' r] with j hj hj'
  rw [add_sub_add_comm]
  exact hj.add hj'

theorem Converges.sub (h : Converges u x) (h' : Converges t y) :
    Converges (fun j => u j - t j) (x-y) := by
  intro r
  filter_upwards [h r,h' r] with j hj hj'
  rw [sub_sub_sub_comm]
  exact hj.sub hj'

theorem Converges.mul (h : Converges u x) (h' : Converges t y) :
    Converges (fun j => u j * t j) (x*y) := by
  obtain ⟨a,ha⟩ := bounded x
  obtain ⟨b,hb⟩ := bounded y
  intro r
  filter_upwards [h a,h (r-b),h' (r-a)] with j hj hj' hj''
  have hu : Small a (u j) := by simpa using hj.add ha
  have ht := hu.mul hj''
  have hw := hj'.mul hb
  rw [add_sub_cancel] at ht
  rw [sub_add_cancel] at hw
  rw [show u j * t j - x * y = u j * (t j - y) + (u j - x) * y by ring]
  exact ht.add hw

theorem Converges.sum {I : Type} {s : Finset I} {f : I → ℕ → Limit} {x : I → Limit}
    (h : ∀ i ∈ s, Converges (f i) (x i)) :
    Converges (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, x i) := by
  intro r
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun i hi => h i hi r)] with j hj
  have ht := Small.sum (s := s) (f := fun i => f i j - x i) hj
  erw [Finset.sum_sub_distrib] at ht
  exact ht

theorem Converges.unique (h : Converges u x) (h' : Converges u y) : x = y := by
  apply sub_eq_zero.mp
  refine Small.vanish fun r => ?_
  obtain ⟨j,hj,hj'⟩ := ((h r).and (h' r)).exists
  simpa only [sub_sub_sub_cancel_left] using hj'.sub hj

theorem Converges.congr (h : Converges u x) (he : ∀ j, u j = t j) : Converges t x :=
  funext he ▸ h

theorem Converges.cauchy (h : Converges u x) :
    ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ k in atTop, Small r (u j - u k) := by
  intro r
  filter_upwards [h r] with j hj
  filter_upwards [h r] with k hk
  simpa only [sub_sub_sub_cancel_right] using hj.sub hk

theorem converges_coherent {f : ℕ → ℕ → ℚ} (hm : ∀ j, Moderate (f j))
    (h : Converges (fun j => value (f j)) x) : coherent realPlace f := by
  intro r
  filter_upwards [h.cauchy r] with j hj
  filter_upwards [hj] with k hk
  rw [← value_small (moderate_sub (hm j) (hm k)),value_sub (hm j) (hm k)]
  exact hk

theorem converges_real {f : ℕ → ℕ → ℚ} {z : ℝ} (hm : ∀ j, Moderate (f j))
    (h : approximates (algebraMap ℚ ℝ) z f) : Converges (fun j => value (f j)) (real z) := by
  intro r
  filter_upwards [h (r-1)] with j hj
  rw [value_def (hm j),real,RingHom.comp_apply,← map_sub]
  exact ⟨_,r-1,rfl,by linarith,by simp only [eq_ratCast] at hj; exact hj⟩

theorem converges_zero {f : ℕ → ℕ → ℚ} (hm : ∀ j, Moderate (f j)) :
    Converges (fun j => value (f j)) 0 ↔ negligible realPlace f := by
  simp only [Converges,sub_zero,value_small (hm _),negligible]

end TruthMines.DigitIndependence
