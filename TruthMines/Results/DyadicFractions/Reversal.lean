module

public import TruthMines.Results.DyadicFractions.Kernel

/-!
# Reversal of a recurrent entrance

For any entrance occurring infinitely often, the transported array
represents the same space at the current evaluation point. This
conclusion holds separately at every sufficiently late point.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {r : ℕ} {t : K} {A : J → Prop} {H : SystemOf (Coord J) r K[X]} {P : ArrayOf J r K}

variable {z : ℕ → K} {Y : ℕ → Tensor J K} {a : ℕ → J → Prop} {B : ℕ}

variable [CharZero K]

theorem Evolution.fixes (h : Evolution t z Y a) (hs : Shortens z (entries ∘ Y) B)
    (hm : MaximalRank z (entries ∘ Y) r) (ho : P ∈ orbit z Y r) (hp : Reduced H (listOf P))
    (ha : Entrance z Y a H A) (x : K) (o : Rows J r) :
    Stable (duplicate r A) (atPoint P x o) := by
  obtain ⟨Q,hq,ht⟩ := h.transport hp ha
  exact (h.bounded hs hm).fixes ho hq ht x o

omit [CharZero K] in
theorem shift_fixed {O : Type} {P : Packet O J K} {x : K} {o : O}
    (hu : Stable A (atPoint P (x^2) o)) (t : K) (b : Bits J) :
    (shift t A (P o) b).eval x = x^level b * atPoint P (x^2) o b := by
  rw [shift_eval]
  exact congrArg (fun v : Bits J → K => x^level b * v b) (hu.shock_eq t)

theorem Evolution.reversed (h : Evolution t z Y a) (hs : Shortens z (entries ∘ Y) B)
    (hm : MaximalRank z (entries ∘ Y) r) (ho : P ∈ orbit z Y r) (hp : Reduced H (listOf P))
    (ha : Entrance z Y a H A) :
    ∀ᶠ n in atTop, a n = A → Visit z Y H (n+1) → Visit z Y H n := by
  obtain ⟨d,hd,hf⟩ := hp.factor
  obtain ⟨m,he⟩ := (h.bounded hs hm).scales ho
  let g : K[X] := Polynomial.expand K 2 d * Polynomial.X^m
  have hg : g ≠ 0 := mul_ne_zero ((Polynomial.expand_ne_zero (by decide : 0 < 2)).mpr hd)
    (pow_ne_zero _ Polynomial.X_ne_zero)
  have hr (x : K) : Represents (atX (pull t A H) x) P x (g.eval x) := by
    intro o b
    rw [atX_minor,pull_factor hf,Polynomial.eval_mul,shift_fixed (h.fixes hs hm ho hp ha (x^2) o),he]
    simp only [g,Polynomial.eval_mul,Polynomial.eval_X_pow,mul_assoc]
  filter_upwards [hs.avoids g hg,hs.avoids d hd] with n hn hn' hen hv
  exact (hr _).transfer hn (represents_at hf _) hn' hp.unit (h.backward hen hv)

theorem Evolution.persist (h : Evolution t z Y a) (hs : Shortens z (entries ∘ Y) B)
    (hm : MaximalRank z (entries ∘ Y) r) (ho : P ∈ orbit z Y r) (hp : Reduced H (listOf P))
    (hr : Repeats z (entries ∘ Y) H) : ∀ᶠ n in atTop, Visit z Y H n := by
  have he : ∀ᶠ n in atTop, Visit z Y H (n+1) → Visit z Y H n := by
    have hu : ∀ᶠ n in atTop, ∀ A, a n = A → Visit z Y H (n+1) → Visit z Y H n := by
      rw [eventually_all]
      intro A
      by_cases ha : Entrance z Y a H A
      · exact h.reversed hs hm ho hp ha
      · rw [Entrance,not_frequently] at ha
        exact ha.mono fun _ hn he hy => (hn ⟨he,hy⟩).elim
    exact hu.mono fun n hn => hn (a n) rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m,hm,hy⟩ := frequently_atTop.mp hr.2 n
  induction m, hm using Nat.le_induction with
  | base => exact hy
  | succ k hk ih => exact ih (hN k (hn.trans hk) hy)

end TruthMines.DyadicFractions
