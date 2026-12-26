module

public import TruthMines.Results.BoundedCycleReset.Kernel

/-!
# A process of attainable profiles

The coordinates of a profile count points of a fiber, the coordinates
of d are densities multiplied by the number n of states. A block acts
on these densities in mean by P. We require this only in the form of
propagation of linear inequalities, so no hypothesis about independence
of the different coordinates is needed.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.BoundedCycleReset

variable {ι : Type*} [Fintype ι]

structure Process (hit : ℕ → (ι → ℕ) → Prop) (d : (ι → ℕ) → ι → ℚ)
    (P : ι → ι → ℚ) (p : ι → ℚ) (B Z n : ℕ) : Prop extends Chain P p B where
  zpos : 0 < Z
  start : ∃ x, hit 0 x ∧ 0 < test p (d x) ∧ ∀ i, x i ≤ 1
  mono : ∀ {t u x}, t ≤ u → hit t x → hit u x
  bounds : ∀ {t x}, hit t x → ∀ i, (x i:ℚ) ≤ d x i ∧ d x i ≤ n
  improve : ∀ {t x}, hit t x → 0 < test p (d x) → (∃ i, d x i < n) →
    ∃ y, hit (t+1) y ∧ 1 ≤ (Z:ℚ) * (test p (d y) - test p (d x))
  propagate : ∀ {t x}, hit t x → ∀ w c, (∀ y, hit (t+1) y → test w (d y) ≤ c) →
    test w (mean P (d x)) ≤ c

namespace Process

variable {hit : ℕ → (ι → ℕ) → Prop} {d : (ι → ℕ) → ι → ℚ}
    {P : ι → ι → ℚ} {p : ι → ℚ} {B Z n t h : ℕ} {x : ι → ℕ}
    (H : Process hit d P p B Z n)

include H

lemma nonneg {t x} (hx : hit t x) (i) : 0 ≤ d x i :=
  (Nat.cast_nonneg _).trans (H.bounds hx i).1

lemma mix (hx : hit t x) (w : ι → ℚ) (a b c : ℚ)
    (hs : ∀ y, hit (t+1) y → a * test w (d y) + b * test p (d y) ≤ c) :
    a * test w (mean P (d x)) + b * test p (d x) ≤ c := by
  have he := H.propagate hx (fun i => a*w i+b*p i) c (by
    intro y hy
    rw [test_mix]
    exact hs y hy)
  rwa [test_mix,H.toChain.stationary] at he

private lemma minorize {w : ι → ℚ} {r : ℕ}
    (hm : mass w = 2*(B:ℚ)) (hw : ∀ i, (r:ℚ) * p i ≤ w i) (hr : r ≤ B) (j) :
    ((r+1:ℕ):ℚ) * p j ≤ walk P w j := by
  let v := fun i => w i - (r:ℚ)*p i
  have hv : mass v = 2*(B:ℚ) - r := by
    have := H.unit
    unfold mass at *
    simp [v,sum_sub_distrib,← mul_sum,hm,this]
  have hw' : walk P v j = walk P w j - (r:ℚ)*p j := by
    simp only [walk,v,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [show ∑ i, p i * P i j = p j from congrFun H.fixed j]
  have he := H.toChain.lower (w := v) (fun i => sub_nonneg.mpr (hw i)) j
  rw [hv,hw'] at he
  have hb : (0:ℚ) < B := by exact_mod_cast H.pos
  have h : 1 ≤ walk P w j - (r:ℚ) * p j := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [he,show (r:ℚ) ≤ B by exact_mod_cast hr]
  push_cast
  linarith only [h,H.toChain.le_one j]

private lemma iterate {w : ι → ℚ} {c : ℚ} {r : ℕ}
    (hx : hit t x) (hm : mass w = 2*(B:ℚ)) (hw : ∀ i, (r:ℚ) * p i ≤ w i)
    (hr : r+h ≤ B) (hs : ∀ y, hit (t+h) y → test w (d y) ≤ c) :
    ((r+h:ℕ):ℚ) * test p (d x) ≤ c := by
  induction h generalizing r w with
  | zero =>
    rw [Nat.add_zero]
    apply le_trans _ (hs _ (by simpa using hx))
    rw [test,test,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw i) (H.nonneg hx i)
  | succ h ih =>
    rw [show r+(h+1) = r+1+h by omega]
    apply ih ((H.toChain.preserve w).trans hm) (H.minorize hm hw (by omega)) (by omega)
    intro y hy
    rw [← test_mean]
    exact H.propagate hy w c (fun z hz => hs z (by simpa [Nat.add_assoc] using hz))

/-- If one coordinate never exceeds L for h further blocks, the
stationary score is bounded by 2BL/h. -/
lemma capped {L : ℚ} (j : ι) (hx : hit t x) (hh : h ≤ B)
    (hs : ∀ y, hit (t+h) y → d y j ≤ L) :
    (h:ℚ) * test p (d x) ≤ 2*B*L := by
  classical
  let w := fun i => if i = j then 2*(B:ℚ) else 0
  have hw : ∀ i, ((0:ℕ):ℚ) * p i ≤ w i := by
    intro i
    simp only [Nat.cast_zero,zero_mul,w]
    split <;> positivity
  have he : ∀ y, hit (t+h) y → test w (d y) ≤ 2*B*L := by
    intro y hy
    simpa [test,w,ite_mul] using mul_le_mul_of_nonneg_left (hs y hy)
      (by positivity : 0 ≤ 2*(B:ℚ))
  simpa using H.iterate hx (by simp [mass,w]) hw (by simpa using hh) he

end Process
end TruthMines.Results.BoundedCycleReset
