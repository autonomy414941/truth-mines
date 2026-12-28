module

public import TruthMines.Results.MetricVoting.ThreeTypes.First
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From bounds at the end of each atom to an integrated prefix bound

For a prefix of mass h and cost J, propagate a nonpositive lower bound
for (J − mh − κh² − E) / √h between successive endpoints.
We compare the full prefix with its initial quarter, allowing a cut
inside an atom. This keeps the error linear in E.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u y : J → ℝ} {w : J → ℕ} {i : J}
  {m g κ E r : ℝ}

def value (S y : J → ℝ) : ℝ := ∑ i, y i * S i

private theorem First.trim (f : First w u y) (hw : Function.Injective w)
    (S : J → ℝ) (hi : Last w y i) (hr : r ≤ mass y) :
    ∃ z, First w u z ∧ z ≤ y ∧ r ≤ mass z ∧ mass z ≤ mass y ∧
      value S y - value S z = (mass y - mass z) * S i ∧
      (mass z = r ∨ ∀ j, 0 < z j → w j < w i) := by
  let l := min (y i) (mass y - r)
  have hlo : 0 ≤ l := le_min hi.1.le (sub_nonneg.mpr hr)
  have hhi : l ≤ y i := min_le_left _ _
  have hr' : l ≤ mass y - r := min_le_right _ _
  let z := fun j => y j - if j = i then l else 0
  have le : z ≤ y := by
    intro j
    simp only [z,sub_le_self_iff]
    split <;> first | exact hlo | exact le_rfl
  have hz : mass z = mass y - l := by simp [z,mass,sum_sub_distrib]
  refine ⟨z,⟨?_,fun j => (le j).trans (f.le j),?_⟩,le,by linarith only [hz,hr'],
    by linarith only [hz,hlo],?_,?_⟩
  · intro j
    by_cases h : j = i
    · simpa [z,h] using hhi
    simpa [z,h] using f.nn j
  · intro j k hp hk
    have hp' := hp.trans_le (le j)
    have hne := mt (congrArg w) (hk.trans_le (hi.2 j hp')).ne
    simp [z,hne,f.full j k hp' hk]
  · rw [hz]
    simp [value,z,sub_mul,sum_sub_distrib,ite_mul]
  · rcases min_choice (y i) (mass y - r) with h|h
    · right
      intro j hp
      refine lt_of_le_of_ne (hi.2 j (hp.trans_le (le j))) ?_
      intro he
      change l = _ at h
      simp [z,hw he,h] at hp
    · left
      change l = _ at h
      linarith only [hz,h]

private theorem root_bound {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) :
    2*h*Real.sqrt p ≤ (h+p)*Real.sqrt h := by
  have e := mul_nonneg (Real.sqrt_nonneg h) (sq_nonneg (Real.sqrt h - Real.sqrt p))
  linarith only [e,congrArg (fun x : ℝ => x*Real.sqrt h) (Real.sq_sqrt hh),
    congrArg (fun x : ℝ => x*Real.sqrt p) (Real.sq_sqrt hh),
    congrArg (fun x : ℝ => x*Real.sqrt h) (Real.sq_sqrt hp)]

private theorem advance {h p t v q Z : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    (le : p ≤ h) (hk : 0 ≤ κ) (hz : 0 ≤ Z)
    (diff : t - v = (h-p)*q)
    (step : m*h + 3*κ*h^2 + t - E ≤ 2*q*h)
    (ih : 0 ≤ Z*Real.sqrt p + (v-m*p-κ*p^2-E)*Real.sqrt r) :
    0 ≤ Z*Real.sqrt h + (t-m*h-κ*h^2-E)*Real.sqrt r := by
  have hstep : 2*h*(v-m*p-κ*p^2-E) ≤ (h+p)*(t-m*h-κ*h^2-E) := by
    linarith only [mul_le_mul_of_nonneg_left step (sub_nonneg.mpr le),
      congrArg (fun x : ℝ => x*h) diff,
      mul_nonneg (mul_nonneg hk hh.le) (sq_nonneg (h-p))]
  apply nonneg_of_mul_nonneg_left _ (add_pos_of_pos_of_nonneg hh hp)
  linarith only [mul_nonneg hh.le ih, mul_le_mul_of_nonneg_right hstep (Real.sqrt_nonneg r),
    mul_le_mul_of_nonneg_left (root_bound hh.le hp) hz]

theorem integrated (hw : Function.Injective w) (f : First w u y)
    (S : J → ℝ) (hg : 0 ≤ g) (hk : 0 ≤ κ) (he : 0 ≤ E)
    (init : ∀ z, First w u z → z ≤ y →
      m * mass z - g * (mass z)^2 - E ≤ value S z)
    (step : ∀ z, First w u z → z ≤ y → ∀ i, Last w z i →
      m * mass z + 3*κ*(mass z)^2 + value S z - E ≤ 2*S i*mass z) :
    mass y * (m + (κ-(κ+g)/8)*mass y) ≤ value S y + 3*E := by
  rcases (mass_nn f.nn).eq_or_lt with h|h
  · have := init y f le_rfl
    rw [← h] at this ⊢
    linarith
  let r := mass y / 4
  let Z := (κ+g)*r^2 + 2*E
  have hr : 0 < r := by unfold r; linarith
  have hz : 0 ≤ Z := add_nonneg (mul_nonneg (add_nonneg hk hg) (sq_nonneg _))
    (mul_nonneg (by norm_num) he)
  let inv := fun z => 0 ≤ Z*Real.sqrt (mass z) +
    (value S z - m*mass z - κ*(mass z)^2 - E)*Real.sqrt r
  have base (z : J → ℝ) (fz : First w u z) (le : z ≤ y) (eq : mass z = r) : inv z := by
    have low := init z fz le
    unfold inv Z
    rw [eq] at low ⊢
    linarith only [mul_le_mul_of_nonneg_right low (Real.sqrt_nonneg r)]
  have all (n : ℕ) (z : J → ℝ) (fz : First w u z) (le : z ≤ y) (ge : r ≤ mass z)
      (bound : ∀ j, 0 < z j → w j < n) : inv z := by
    induction n generalizing z with
    | zero =>
      obtain ⟨i,hi⟩ := exists_pos (hr.trans_le ge)
      exact False.elim (Nat.not_lt_zero _ (bound i hi))
    | succ n ih =>
      have pos := hr.trans_le ge
      obtain ⟨i,hi⟩ := last_exists w pos
      obtain ⟨p,fp,lp,rp,pe,diff,stop⟩ := fz.trim hw S hi ge
      have lpy := lp.trans le
      apply advance pos (hr.trans_le rp).le pe hk hz diff (step z fz le i hi)
      change inv p
      rcases stop with eq|lt
      · exact base p fp lpy eq
      exact ih p fp lpy rp (fun j hj => lt_of_lt_of_le (lt j hj)
        (Nat.le_of_lt_succ (bound i hi.1)))
  have hbound (j : J) (_ : 0 < y j) : w j < (∑ i, w i) + 1 :=
    Nat.lt_succ_of_le (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hi := all _ y f le_rfl (by unfold r; linarith) hbound
  have eq : Real.sqrt (mass y) = 2 * Real.sqrt r := by
    have hs : (Real.sqrt (mass y))^2 = (2*Real.sqrt r)^2 := by
      rw [mul_pow,Real.sq_sqrt h.le,Real.sq_sqrt hr.le]
      unfold r
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with eq|eq
    · exact eq
    linarith only [eq,Real.sqrt_pos.mpr hr,Real.sqrt_nonneg (mass y)]
  unfold inv at hi
  rw [eq] at hi
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
  unfold Z at hi
  unfold r at hi ⊢
  linarith only [hi]

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
