module

public import TruthMines.Results.GeometricFractions.UnitScale
public import TruthMines.Results.GeometricFractions.Cancellation
public import TruthMines.Results.GeometricFractions.Selection

/-!
# Lifting algebraic relations to identities of series

Approximate a basis of monomials with a common denominator. For each
fixed approximation the quadratic norm forces an exact relation in
the tail of the sequence. Polynomial elimination rules out a nonzero
moving relation, using formal independence of the orbit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions.Window

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology
open TruthMines.SparseFractions

open Asymptotics

variable {a : ℤ} {K I : Type} [Field K] [CharZero K] [Fintype I] {r : Root a K}
  {b : Pattern I K} {d : I → ℕ} (w : Window r.σ b) {A : ℕ → Index d → K} {U : ℕ → ℝ}

theorem kills_pade (hr : Generated r) (hd : ∀ j i, 0 ≤ r.σ (b.t j i))
    (hu : UnitScale r (w.z 0) U) (ha : w.Relation A) {B : ℕ}
    (hb : ∀ s, Control r (fun n => U n ^ B) (fun n => A n s))
    {R : Index d → K[X]} (hp : Pade (b.terms d) (2*B) R) :
    Kills (w.z 0) A R := by
  obtain ⟨D,Q,hR,hQ⟩ := hp
  have he := w.small_sum hd ha (fun s => (hb s).bound) Q R (k := D+2*B+1) hQ
  have hc : Control r (fun n => U n ^ (B+D))
      (fun n => ∑ s, A n s * (R s).eval (w.z 0 n)) := by
    simp only [pow_add]
    exact Control.sum fun s _ => (hb s).mul (hu.poly hr (hR s))
  have hb' := he.abs_left.abs_right.mul (isBigO_refl (fun n => U n ^ (B+D)) atTop)
  exact hc.zero (hb'.trans_tendsto (hu.compare (w.small 0) B D))

theorem lift_at (hr : Generated r) (hd : ∀ j i, 0 ≤ r.σ (b.t j i))
    (hu : UnitScale r (w.z 0) U) (ha : w.Relation A) {B : ℕ}
    (hb : ∀ s, Control r (fun n => U n ^ B) (fun n => A n s)) (i : Index d)
    (h : ∀ W : Index d → K[X], W i ≠ 0 → ∑ j, (W j : K⟦X⟧) * b.terms d j ≠ 0) :
    ∀ᶠ n in atTop, A n i = 0 := by
  refine zero_at i (fun W hw => ?_) (hu.avoids (w.small 0))
  obtain ⟨R,hp,_,_,hR⟩ := pade_pair (h W hw) (2*B)
  exact ⟨R,w.kills_pade hr hd hu ha hb hp,hR⟩

theorem lift (hr : Generated r) (hd : Distinct r.σ b.t)
    (hu : UnitScale r (w.z 0) U) (ha : w.Relation A) {B : ℕ}
    (hb : ∀ s, Control r (fun n => U n ^ B) (fun n => A n s)) :
    ∀ᶠ n in atTop, A n = 0 := by
  have hs : Separates (Kills (w.z 0) A) := by
    intro W hw
    obtain ⟨R,hp,hR⟩ := (b.independent d hd).pade (2*B) W hw
    exact ⟨R,w.kills_pade hr hd.nonneg hu ha hb hp,hR⟩
  exact hs.zero (hu.avoids (w.small 0))

end TruthMines.GeometricFractions.Window
