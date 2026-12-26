module

public import Mathlib.Algebra.Order.Ring.Pow
public import TruthMines.Results.BoundedCycleReset.Process
public import TruthMines.Results.BoundedCycleReset.Barrier

/-!
# Returning to bounded counts after a strict increase

Above the previous best score on bounded profiles, the second
weighted sum contracts in mean. Multiply the score excess by an
exponential in the remaining time. An induction gives a linear
inequality at each earlier time, until integrality rules out even
one unit of improvement.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.BoundedCycleReset

variable {ι : Type*} [Fintype ι] {hit : ℕ → (ι → ℕ) → Prop} {d : (ι → ℕ) → ι → ℚ}
    {P : ι → ι → ℚ} {p w : ι → ℚ} {B Z n t T D E h : ℕ} {x : ι → ℕ}

/-- Conditions on profiles through time T outside the box [0,D]. -/
structure Return (hit : ℕ → (ι → ℕ) → Prop) (d : (ι → ℕ) → ι → ℚ)
    (P : ι → ι → ℚ) (w : ι → ℚ) (T D E : ℕ) : Prop where
  pos : 0 < E
  weights : ∀ i, 0 ≤ w i ∧ w i ≤ (E:ℚ)
  outside : ∀ x, hit T x → (∃ i, D < x i) →
    1 ≤ test w (d x) ∧ (1+1/(2*(E:ℚ))) * test w (mean P (d x)) ≤ test w (d x)

namespace Process

variable (H : Process hit d P p B Z n)

include H

lemma returning {A J U : ℕ}
    (ha : ∃ i, 1 ≤ (A:ℚ) * p i)
    (hgap : ∀ i, (A:ℚ) * p i < 1 → (J:ℚ) * p i ≤ 1)
    (hD : 4 * Fintype.card ι * (A * U) ≤ D)
    (he : 0 < E) (hE : 2*A*B ≤ E * J)
    (hu : ∀ x, hit T x → test p (d x) ≤ U) :
    ∃ w, Return hit d P w T D E := by
  obtain ⟨v,W,hc⟩ := Barrier.exists_complete H.toChain ha
  have hw (i) : v i ≤ (E:ℚ) := by
    rcases lt_or_ge ((A:ℚ)*p i) 1 with hi|hi
    · refine (W.bound i).trans ?_
      have he' : (2:ℚ)*A*B ≤ E*(J:ℚ) := by exact_mod_cast hE
      exact (mul_le_mul_of_nonneg_right he' (H.prob i).le).trans (by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (hgap i hi))
    rw [W.vanish i hi]
    positivity
  refine ⟨v,he,fun i => ⟨W.nonneg i,hw i⟩,?_⟩
  rintro x hx ⟨j,hj⟩
  have hsmall (i) (hi : 1 ≤ (A:ℚ) * p i) : d x i ≤ (A:ℚ) * U := by
    have hh := (test_single (fun k => (H.prob k).le) (H.nonneg hx) i).trans (hu x hx)
    linarith only [mul_le_mul_of_nonneg_right hi (H.nonneg hx i),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℚ) A)]
  have hj' : 4 * (Fintype.card ι:ℚ) * ((A:ℚ) * U) < d x j :=
    lt_of_lt_of_le (by exact_mod_cast (lt_of_le_of_lt hD hj)) (H.bounds hx j).1
  refine ⟨?_,Barrier.contract H.toChain W hc he hw (H.nonneg hx)
    (by positivity) hsmall ⟨j,hj'⟩⟩
  have hcard : (1:ℚ) ≤ Fintype.card ι := by
    let : Nonempty ι := ⟨j⟩
    exact_mod_cast Fintype.card_pos
  have hj'' : (A:ℚ) * p j < 1 := by
    by_contra! h
    linarith only [hsmall j h,hj',mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ (A:ℚ)*U by positivity),show 0 ≤ (A:ℚ)*U by positivity]
  have hw' : 0 ≤ walk P v j :=
    sum_nonneg (fun i _ => mul_nonneg (W.nonneg i) (H.toChain.nonneg _ _))
  have hv : 1 ≤ v j := by linarith only [hc j hj'',hw']
  have hd : 1 ≤ d x j := (le_trans (by exact_mod_cast (show 1 ≤ x j by omega)) (H.bounds hx j).1)
  exact (one_le_mul_of_one_le_of_one_le hv hd).trans
    (test_single W.nonneg (H.nonneg hx) j)

variable (R : Return hit d P w T D E)
include R

private lemma excess {c : ℚ} (hc : 0 ≤ c) (hx : hit t x) (ht : t+h ≤ T)
    (hmax : ∀ y, hit (t+h) y → (∀ i, y i ≤ D) → test p (d y) ≤ c) :
    (1+1/(2*(E:ℚ)))^h * (test p (d x) - c) ≤ (n:ℚ) * test w (d x) := by
  have hw : 0 ≤ test w (d x) :=
    sum_nonneg fun i _ => mul_nonneg (R.weights i).1 (H.nonneg hx i)
  by_cases hle : test p (d x) ≤ c
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
      (mul_nonneg (by positivity) hw)
  have he : ∃ i, D < x i := by
    by_contra! h
    exact hle (hmax x (H.mono (Nat.le_add_right ..) hx) h)
  obtain ⟨hl,hd⟩ := R.outside x (H.mono ((Nat.le_add_right _ _).trans ht) hx) he
  clear hle he hw
  induction h generalizing x t with
  | zero =>
    have hu := test_mono (fun i => (H.prob i).le) (fun i => (H.bounds hx i).2)
    rw [H.unit,one_mul] at hu
    rw [pow_zero,one_mul]
    exact ((sub_le_self _ hc).trans hu).trans (le_mul_of_one_le_right (by positivity) hl)
  | succ h ih =>
    let a : ℚ := 1+1/(2*(E:ℚ))
    have hm := H.mix hx w (-(n:ℚ)) (a^h) (a^h*c) (by
      intro y hy
      by_cases hle : test p (d y) ≤ c
      · have hw : 0 ≤ test w (d y) :=
          sum_nonneg fun i _ => mul_nonneg (R.weights i).1 (H.nonneg hy i)
        exact (add_le_of_nonpos_left
          (mul_nonpos_of_nonpos_of_nonneg (by simp) hw)).trans
            (mul_le_mul_of_nonneg_left hle (by unfold a; positivity))
      have ht' : t+1+h ≤ T := by omega
      have hy' : hit (t+h.succ) y := H.mono (by omega) hy
      have hb : ∃ i, D < y i := by
        by_contra! hh
        exact hle (hmax y hy' hh)
      obtain ⟨hl',hd'⟩ := R.outside y (H.mono (by omega) hy) hb
      have hu := ih hy ht' (by rwa [show t+1+h=t+h.succ by omega]) hl' hd'
      change a^h * _ ≤ _ at hu
      linarith only [hu])
    change a^(h+1) * _ ≤ _
    change a * _ ≤ _ at hd
    rw [pow_succ',mul_assoc]
    have hu : a^h * (test p (d x) - c) ≤ (n:ℚ) * test w (mean P (d x)) := by
      linarith only [hm]
    have ha : 0 ≤ a := by unfold a; positivity
    linarith only [mul_le_mul_of_nonneg_left hu ha,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℚ) n)]


/-- A strict improving step can be followed by a short return to the
box without losing the improvement. -/
theorem extend {L : ℕ} (hL : Z*n^2*Fintype.card ι*E < 2^L)
    (hx : hit t x) (ht : t+(2*E*L+1) ≤ T) (hc : 0 < test p (d x))
    (hsmall : ∃ i, d x i < n) :
    ∃ y, hit (t+(2*E*L+1)) y ∧ (∀ i, y i ≤ D) ∧ test p (d x) < test p (d y) := by
  by_contra! h
  obtain ⟨z,hz,hg⟩ := H.improve hx hc hsmall
  have he : (0:ℚ) < 2*E := by have := R.pos; positivity
  let a := 1+1/(2*(E:ℚ))
  have ha : (2:ℚ) ≤ a^(2*E) := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 1/(2*(E:ℚ))) (by
      have : (0:ℚ) < 1/(2*(E:ℚ)) := by positivity
      linarith) (2*E))
    push_cast
    rw [mul_one_div,div_self he.ne']
    norm_num
  have hb : (Z:ℚ)*n^2*Fintype.card ι*E < a^(2*E*L) := by
    rw [pow_mul]
    exact lt_of_lt_of_le (by exact_mod_cast hL : (Z:ℚ)*n^2*Fintype.card ι*E < 2^L)
      (pow_le_pow_left₀ (by norm_num) ha _)
  have heq : t+1+2*E*L = t+(2*E*L+1) := by omega
  have hex := H.excess R hc.le hz (h := 2*E*L) (by rwa [heq]) (by rwa [heq])
  change a^(2*E*L) * _ ≤ _ at hex
  have hm : test w (d z) ≤ (Fintype.card ι:ℚ) * (E*n) := by
    have hu := test_mono (fun i => (R.weights i).1) (fun i => (H.bounds hz i).2)
    have hmass : mass w ≤ (Fintype.card ι:ℚ) * E := by
      simpa only [mass,sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => (R.weights i).2)
    rw [← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_right hmass (by positivity))
  have hh : 0 ≤ a^(2*E*L) := by unfold a; positivity
  linarith only [hb,mul_le_mul_of_nonneg_left hg hh,
    mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg (α := ℚ) Z),
    mul_le_mul_of_nonneg_left hm (show (0:ℚ) ≤ Z*n by positivity)]

end Process
end TruthMines.Results.BoundedCycleReset
