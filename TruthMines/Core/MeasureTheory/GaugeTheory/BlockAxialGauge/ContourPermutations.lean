/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.SignedContours
public import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Group

/-!
# The short-curvature estimate for all coordinate orders

Adjacent interchanges of signed coordinate runs give transported rectangles.
The triangular bound on the number of adjacent interchanges gives a common
trace-zero chart for the entire finite contour family.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open LogMean Function

variable {N : ℕ} {L : Fin 4 → ℕ}

private def SmallWord (δ : ℝ) (A : SUN N) (n : ℕ) : Prop :=
  ∃ l : List (SUN N), l.length ≤ n ∧ l.prod = A ∧ ∀ u ∈ l, sunLogWithin δ 1 u

private theorem smallWord_mono {δ : ℝ} {A : SUN N} {n m : ℕ} (h : SmallWord δ A n) (hn : n ≤ m) :
    SmallWord δ A m := by
  obtain ⟨l, hl, hA, hs⟩ := h
  exact ⟨l, hl.trans hn, hA, hs⟩

private theorem smallWord_one (δ : ℝ) : SmallWord δ (1 : SUN N) 0 :=
  ⟨[], Nat.zero_le _, rfl, by simp⟩

private theorem smallWord_single {δ : ℝ} {A : SUN N} (hA : sunLogWithin δ 1 A) :
    SmallWord δ A 1 :=
  ⟨[A], le_rfl, by simp, by simpa only [List.mem_singleton, forall_eq] using hA⟩

private theorem smallWord_mul {δ : ℝ} {A B : SUN N} {n m : ℕ}
    (hA : SmallWord δ A n) (hB : SmallWord δ B m) : SmallWord δ (A * B) (n + m) := by
  obtain ⟨l, hl, hL, hls⟩ := hA
  obtain ⟨k, hk, hK, hks⟩ := hB
  refine ⟨l ++ k, ?_, by simp only [List.prod_append, hL, hK], ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hl hk
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hls u h
    · exact hks u h

private theorem smallWord_conj {δ : ℝ} {A : SUN N} {n : ℕ}
    (hA : SmallWord δ A n) (g : SUN N) : SmallWord δ (g * A * g⁻¹) n := by
  obtain ⟨l, hl, hL, hls⟩ := hA
  let c := MulAut.conj g
  refine ⟨l.map c, by simpa only [List.length_map] using hl, ?_, ?_⟩
  · rw [← map_list_prod c, hL]
    rfl
  · intro u hu
    obtain ⟨v, hv, h⟩ := List.mem_map.mp hu
    subst u
    simpa only [c, MulAut.conj_apply, mul_one, mul_inv_cancel] using
      sunLogWithin_mul_mul g g⁻¹ (hls v hv)

private def relativeContour (U : GaugeConfig N L) (d : Fin 4 → AxisRun) (x : Site4D L)
    (l k : List (Fin 4)) : SUN N := contourHolonomy U d x l * (contourHolonomy U d x k)⁻¹

private theorem relativeContour_trans (U : GaugeConfig N L) (d : Fin 4 → AxisRun) (x : Site4D L)
    (l k j : List (Fin 4)) :
    relativeContour U d x l k * relativeContour U d x k j = relativeContour U d x l j := by
  unfold relativeContour
  group

private theorem smallWord_relative_cons {δ : ℝ} {U : GaugeConfig N L} {d : Fin 4 → AxisRun}
    {x : Site4D L} {l k : List (Fin 4)} {m : ℕ} (i : Fin 4)
    (h : SmallWord δ (relativeContour U d (runShift x i (d i)) l k) m) :
    SmallWord δ (relativeContour U d x (i :: l) (i :: k)) m := by
  have heq : relativeContour U d x (i :: l) (i :: k) =
      runHolonomy U x i (d i) * relativeContour U d (runShift x i (d i)) l k *
        (runHolonomy U x i (d i))⁻¹ := by
    simp only [relativeContour, contourHolonomy]
    group
  rw [heq]
  exact smallWord_conj h _

section CurvatureBound

variable (U : GaugeConfig N L) (d : Fin 4 → AxisRun) {δ ε : ℝ}
variable (hδ : 0 ≤ δ) (hδs : δ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
variable (hfield : ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p))
variable (harea : ∀ a b : Fin 4, (((d a).length * (d b).length : ℕ) : ℝ) * ε ≤ δ/2)

include hδ hδs hε hεs hfield harea in
private theorem smallWord_relative_swap (x : Site4D L) (a b : Fin 4) (l : List (Fin 4)) :
    SmallWord δ (relativeContour U d x (a :: b :: l) (b :: a :: l)) 1 := by
  by_cases hab : a = b
  · subst b
    simpa only [relativeContour, mul_inv_cancel] using
      (smallWord_mono (smallWord_one (N := N) δ) (Nat.zero_le 1))
  · have hRel : relativeContour U d x (a :: b :: l) (b :: a :: l) =
        runSwapDifference U x a b (d a) (d b) := by
      simp only [relativeContour, contourHolonomy, runSwapDifference,
        runShift_comm x b a (d b) (d a)]
      group
    rw [hRel]
    exact smallWord_single (runSwapDifference_small hδ hδs hε hεs U x a b hab
      (d a) (d b) hfield (harea a b))

include hδ hδs hε hεs hfield harea in
private theorem smallWord_moveToFront (x : Site4D L) (a : Fin 4) (p k : List (Fin 4)) :
    SmallWord δ (relativeContour U d x (p ++ a :: k) (a :: (p ++ k))) p.length := by
  induction p generalizing x with
  | nil => simpa only [List.nil_append, List.length_nil, relativeContour, mul_inv_cancel] using
      (smallWord_one (N := N) δ)
  | cons b p ih =>
    have h1 := smallWord_relative_cons b (ih (runShift x b (d b)))
    have h2 := smallWord_relative_swap U d hδ hδs hε hεs hfield harea x b a (p ++ k)
    have h := smallWord_mul h1 h2
    change SmallWord δ
      (relativeContour U d x (b :: (p ++ a :: k)) (b :: a :: (p ++ k)) *
        relativeContour U d x (b :: a :: (p ++ k)) (a :: b :: (p ++ k))) (p.length + 1) at h
    rw [relativeContour_trans] at h
    exact h

private def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => n + triangle n

include hδ hδs hε hεs hfield harea in
private theorem smallWord_relative_perm (x : Site4D L) (l k : List (Fin 4)) (hk : l.Perm k) :
    SmallWord δ (relativeContour U d x l k) (triangle k.length) := by
  induction k generalizing x l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp hk.length_eq
    subst l
    simpa only [relativeContour, mul_inv_cancel, List.length_nil, triangle] using
      (smallWord_one (N := N) δ)
  | cons a k ih =>
    have ha : a ∈ l := hk.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨p, q, rfl, -⟩ := List.eq_append_cons_of_mem ha
    have hpull : (p ++ a :: q).Perm (a :: (p ++ q)) := List.perm_middle
    have hp : (p ++ q).Perm k := (hpull.symm.trans hk).cons_inv
    have hlen : p.length ≤ k.length := by
      have hp' := hp.length_eq
      simp only [List.length_append] at hp'
      omega
    have h1 := smallWord_moveToFront U d hδ hδs hε hεs hfield harea x a p q
    have h2 := smallWord_relative_cons a (ih (runShift x a (d a)) (p ++ q) hp)
    have h := smallWord_mul h1 h2
    rw [relativeContour_trans] at h
    apply smallWord_mono h
    simpa only [List.length_cons, triangle] using Nat.add_le_add_right hlen (triangle k.length)

private theorem triangle_mono : Monotone triangle := by
  apply monotone_nat_of_le_succ
  intro n
  change triangle n ≤ n + triangle n
  omega

include hδ hδs hε hεs hfield harea in
/-- Any two orders of at most four signed runs have a common genuine
trace-zero chart when the six-rectangle budget is at most half the radius. -/
theorem contourHolonomy_within_of_perm {ρ : ℝ} (hρ : 0 ≤ ρ) (hρs : ρ ≤ 1/128)
    (hbudget : (6 : ℝ) * δ ≤ ρ/2) (x : Site4D L) {l k : List (Fin 4)}
    (hk : l.Perm k) (hlen : k.length ≤ 4) :
    sunLogWithin ρ (contourHolonomy U d x l) (contourHolonomy U d x k) := by
  have hb : triangle l.length ≤ 6 := by
    have hh := hk.length_eq
    rw [hh]
    exact triangle_mono hlen
  have hw := smallWord_relative_perm U d hδ hδs hε hεs hfield harea x k l hk.symm
  obtain ⟨w, hwlen, hwprod, hwsmall⟩ := hw
  have htotal : (w.length : ℝ) * δ ≤ ρ/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hwlen.trans hb) hδ).trans hbudget
  have hchart := sunLogWithin_product hρ hρs hδ (hδs.trans (by norm_num)) w hwsmall htotal
  rw [hwprod] at hchart
  have h := sunLogWithin_mul_mul (1 : SUN N) (contourHolonomy U d x l) hchart
  simpa only [relativeContour, one_mul, mul_assoc, inv_mul_cancel, mul_one] using h

end CurvatureBound

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
