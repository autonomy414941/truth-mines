module

public import TruthMines.Results.SphericalPoints.Known

/-!
# Propagation of coefficient bounds

For a coefficient of order `d ≥ 2` in coordinate `i` the Hessian
controls its product with the constant term of that coordinate. The
Jacobian then controls its product with the square of either other
constant term. This argument works in any subring allowing division by
positive integers, including rings of functions with uniform bounds.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R] {T : Subring R} {d m n : ℕ} {f g : R[X]}

private lemma Known.diffAt (hf : Known T d f) (i : ℕ) (hi : i < d) :
    (derivative f).coeff i ∈ T := by
  rw [coeff_derivative]
  exact T.mul_mem (hf _ hi) (T.add_mem (by simp) T.one_mem)

private lemma hes_mem (hT : DividesNat T) (hn : 0 < n) (hf : Known T (d+1) f)
    (he : Known T d (hes n f)) : f.coeff 0 * f.coeff (d+2) ∈ T := by
  have hn' : Known T d (n-1 : R[X]) := by
    simpa using (Known.nat (T := T) (n := d) n).sub (Known.nat 1)
  have hc := T.add_mem (he d le_rfl) ((hn'.mul (hf.diff.pow 2)) d le_rfl)
  rw [hes, coeff_sub, sub_add_cancel, mul_assoc, coeff_natCast_mul] at hc
  have h := (hf.mono (Nat.le_succ d)).leading (g := derivative (derivative f))
    (fun i hi => hf.diff.diffAt i hi) (hT n hn hc)
  rw [coeff_derivative, coeff_derivative] at h
  apply hT (d+1) (by omega)
  apply hT (d+2) (by omega)
  convert h using 1
  push_cast
  ring

private lemma jac_mem (hT : DividesNat T) (hm : 0 < m)
    (hf : Known T (d+1) f) (hg : Known T (d+1) g)
    (he : Known T (d+1) (jac m n f g))
    (ha : f.coeff 0 * f.coeff (d+2) ∈ T) :
    f.coeff 0^2 * g.coeff (d+2) ∈ T := by
  have hr := hf.remainder (g := derivative g)
    (fun i hi => hg.diff i (by omega))
  have hs := hg.remainder (g := derivative f)
    (fun i hi => hf.diff i (by omega))
  have hc := he (d+1) le_rfl
  rw [jac, coeff_sub, mul_assoc, mul_assoc (n : R[X]),
    coeff_natCast_mul, coeff_natCast_mul] at hc
  have ho := T.add_mem (T.sub_mem hc (T.mul_mem (by simp : (m : R) ∈ T) hr))
    (T.mul_mem (by simp : (n : R) ∈ T) hs)
  rw [coeff_derivative, coeff_derivative] at ho
  have he' : (d+2 : ℕ) * ((m : R)*f.coeff 0*g.coeff (d+2) -
      n*g.coeff 0*f.coeff (d+2)) ∈ T := by
    convert ho using 1
    push_cast
    ring
  have hw := T.add_mem (T.mul_mem (hf 0 (by omega)) (hT (d+2) (by omega) he'))
    (T.mul_mem (T.mul_mem (by simp : (n : R) ∈ T) (hg 0 (by omega))) ha)
  apply hT m hm
  convert hw using 1
  ring

def Spans (T : Subring R) (x : Slot → R) : Prop :=
  ∀ z, (∀ i, x i ^ 2 * z ∈ T) → z ∈ T

namespace Identities

variable {s : Signature} {A : Slot → R} {F : Slot → R[X]}

theorem propagate (h : Identities s A F) (hT : DividesNat T)
    (hA : ∀ i, A i ∈ T) (h₀ : Spans T fun i => (F i).coeff 0)
    (h₁ : ∀ i, Known T 1 (F i)) (k : ℕ) (i : Slot) : Known T (k+1) (F i) := by
  induction k generalizing i with
  | zero => exact h₁ i
  | succ k ih =>
    have hh (j : Slot) : (F j).coeff 0 * (F j).coeff (k+2) ∈ T := by
      apply hes_mem hT (s.npos j) (ih j)
      rw [h.hessian]
      have hN : Known T k (s.n j-1 : R[X]) := by
        simpa using (Known.nat (T := T) (n := k) (s.n j)).sub (Known.nat 1)
      have hk (l : Slot) := (ih l).mono (Nat.le_succ k)
      exact ((((((Known.nat _).pow 2).mul hN).mul (Known.const (hA _))).mul
        (Known.const (hA _))).mul ((hk _).pow _)).mul ((hk _).pow _)
    have hj (j : Slot) : Known T (k+1)
        (jac (s.n j.next) (s.n j.prev) (F j.next) (F j.prev)) := by
      rw [h.jacobi]
      exact (((Known.nat _).mul (Known.nat _)).mul (Known.const (hA j))).mul ((ih j).pow _)
    intro l hl
    by_cases hle : l ≤ k+1
    · exact ih i l hle
    rw [show l=k+2 by omega]
    apply h₀
    intro j
    rcases Slot.casesOf i j with rfl|rfl|rfl
    · rw [pow_two, mul_assoc]
      exact T.mul_mem (ih _ 0 (by omega)) (hh _)
    · have he := hj i.prev
      simp only [Slot.prev_next, Slot.prev_prev] at he
      have hneg : Known T (k+1) (jac (s.n i.next) (s.n i) (F i.next) (F i)) := by
        intro l hl
        have hmem := T.neg_mem (he l hl)
        simpa only [jac, coeff_sub, neg_sub] using hmem
      exact jac_mem hT (s.npos _) (ih _) (ih _) hneg (hh _)
    · have he := hj i.next
      simp only [Slot.next_next, Slot.next_prev] at he
      exact jac_mem hT (s.npos _) (ih _) (ih _) he (hh _)

end Identities

end SphericalPoints
