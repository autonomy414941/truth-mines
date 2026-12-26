module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted binary Laplace bound for the quotient of the local twirl

Greedy elimination chooses a basis minimizing a weighted sum of costs.
Exponential tangency then compares its partition function directly with
that of the original family. No polytope separation is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ReverseMagic.BinaryLaplace
open Finset

variable {V ι : Type} [AddCommGroup V] [Fintype ι]
variable (f : ι → V →+ ZMod 2)

def active (S : Finset V) : Finset ι := by
  classical
  exact univ.filter fun i => ∃ x ∈ S, f i x ≠ 0

theorem mem_active {S : Finset V} {i : ι} :
    i ∈ active f S ↔ ∃ x ∈ S, f i x ≠ 0 := by
  classical
  simp [active]

def bit (i : ι) (x : V) : ℝ := if f i x = 0 then 0 else 1

def mass (w : ι → ℝ) (x : V) : ℝ := ∑ i, w i * bit f i x

def count (B : Finset ι) (x : V) : ℝ := ∑ i ∈ B, bit f i x

private theorem two_ne {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a + b = 0 := by
  revert ha hb b a
  decide

omit [Fintype ι] in
private theorem split_zero {M : Type} [AddCommMonoid M]
    (htwo : ∀ x : V, x+x=0) (S : Finset V) (hadd : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (i : ι) (a : V) (ha : a ∈ S) (hai : f i a ≠ 0) (F : V → M) :
    ∑ x ∈ S, F x =
      ∑ x ∈ S.filter (fun x => f i x = 0), F x +
      ∑ x ∈ S.filter (fun x => f i x = 0), F (x+a) := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun x => f i x = 0) F]
  congr 1
  refine sum_bij' (fun x _ => x+a) (fun x _ => x+a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hadd x hs a ha, by rw [map_add]; exact two_ne hx' hai⟩
  · intro x hx
    obtain ⟨hs,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hadd x hs a ha, by simpa [map_add,hx'] using hai⟩
  · intro x hx
    rw [add_assoc, htwo a, add_zero]
  · intro x hx
    rw [add_assoc, htwo a, add_zero]
  · intro x hx
    rw [add_assoc, htwo a, add_zero]

omit [Fintype ι] in
private theorem split_exp (K : Finset V) (i : ι)
    (hz : ∀ x ∈ K, f i x = 0) (B : Finset ι) [DecidableEq ι] (hi : i ∉ B)
    (u R : ℝ) (hB : ∀ v, ∑ x ∈ K, Real.exp (-u * count f B (x+v)) = R)
    (v z : V) :
    ∑ x ∈ K, Real.exp (-u * count f (insert i B) (x+z+v)) =
      Real.exp (-u * bit f i (z+v)) * R := by
  rw [← hB (z+v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [add_assoc, ← Real.exp_add]
  have hxi : bit f i (x+(z+v)) = bit f i (z+v) := by
    simp [bit,map_add,hz x hx]
  simp only [count, Finset.sum_insert hi,hxi,mul_add]

/-- A lower bound on total weight nonzero on every binary subspace. -/
def Covers (S : Finset V) (w : ι → ℝ) (u : ℝ) : Prop :=
  ∀ (T : Finset V) (k : ℕ), T ⊆ S → 0 ∈ T →
    (∀ x ∈ T, ∀ y ∈ T, x+y ∈ T) → T.card = 2^k →
    u * (k : ℝ) ≤ ∑ i ∈ active f T, w i

private theorem greedy (htwo : ∀ x : V, x+x=0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (u : ℝ) (hu : 0 < u) (y : ℝ)
    (q : ℕ) (S : Finset V) (h0 : 0 ∈ S) (hadd : ∀ x ∈ S, ∀ z ∈ S, x+z ∈ S)
    (hc : S.card = 2^q) (hcov : Covers f S w u) (c : ι → ℝ) (hn : ∀ i, 0 ≤ c i) :
    ∃ B : Finset ι, B ⊆ active f S ∧ B.card = q ∧
      u * (∑ i ∈ B, c i) ≤ ∑ i, w i * c i ∧
      ∀ v, ∑ x ∈ S, Real.exp (-y * u * count f B (x+v)) = (1+Real.exp (-y*u))^q := by
  classical
  induction q generalizing S c with
  | zero =>
    have hs : S = {0} := by
      obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (by simpa using hc)
      simpa [hz] using congrArg (fun t : V => ({t} : Finset V)) (show z = 0 by
        simpa [hz] using (Finset.mem_singleton.mp (show (0:V) ∈ ({z} : Finset V) by rwa [← hz])).symm)
    refine ⟨∅, empty_subset _, by simp, ?_, ?_⟩
    · simpa using Finset.sum_nonneg (s := univ) (fun i _ => mul_nonneg (hw i) (hn i))
    · simp [hs,count]
  | succ q ih =>
    have hsum := hcov S (q+1) (by rfl) h0 hadd hc
    have hne : (active f S).Nonempty := by
      by_contra! h
      rw [h, Finset.sum_empty] at hsum
      have : 0 < u * ((q+1:ℕ) : ℝ) := by positivity
      exact (not_lt.mpr hsum) this
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (active f S) c hne
    obtain ⟨a,ha,hai⟩ := (mem_active f).mp hi
    let K := S.filter fun x => f i x = 0
    have hK : K ⊆ S := filter_subset _ _
    have hz : ∀ x ∈ K, f i x = 0 := fun _ hx => (mem_filter.mp hx).2
    have hK0 : (0:V) ∈ K := mem_filter.mpr ⟨h0,map_zero _⟩
    have hKa : ∀ x ∈ K, ∀ z ∈ K, x+z ∈ K := by
      intro x hx z hzz
      exact mem_filter.mpr ⟨hadd x (hK hx) z (hK hzz),by rw [map_add,hz x hx,hz z hzz,add_zero]⟩
    have hKc : K.card = 2^q := by
      have hh := split_zero f htwo S hadd i a ha hai (fun _ => (1:ℕ))
      simp only [Finset.sum_const, smul_eq_mul,mul_one, hc, pow_succ] at hh
      change 2^q * 2 = K.card + K.card at hh
      omega
    have hKcov : Covers f K w u := fun T k h => hcov T k (h.trans hK)
    let c' := fun j => c j - if j ∈ active f S then c i else 0
    have hn' : ∀ j, 0 ≤ c' j := by
      intro j
      dsimp [c']
      split
      · exact sub_nonneg.mpr (hmin j (by assumption))
      · simpa using hn j
    obtain ⟨B,hB,hsize,hcost,hZ⟩ := ih K hK0 hKa hKc hKcov c' hn'
    have hBS : B ⊆ active f S := by
      intro j hj
      obtain ⟨x,hx,hnx⟩ := (mem_active f).mp (hB hj)
      exact (mem_active f).mpr ⟨x,hK hx,hnx⟩
    have hnot : i ∉ B := by
      intro hb
      obtain ⟨x,hx,hnx⟩ := (mem_active f).mp (hB hb)
      exact hnx (hz x hx)
    refine ⟨insert i B, insert_subset hi hBS, by rw [card_insert_of_notMem hnot,hsize],?_,?_⟩
    · have hleft : ∑ j ∈ B, c' j = (∑ j ∈ B, c j) - q * c i := by
        calc
          _ = ∑ j ∈ B, (c j - c i) := sum_congr rfl fun j hj => by simp [c',hBS hj]
          _ = _ := by rw [sum_sub_distrib,sum_const,hsize,nsmul_eq_mul]
      have hright : ∑ j, w j * c' j = (∑ j, w j*c j) - (∑ j ∈ active f S, w j)*c i := by
        simp [c', mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hleft, hright] at hcost
      rw [sum_insert hnot]
      have hmul := mul_le_mul_of_nonneg_right hsum (hn i)
      push_cast at hmul
      linarith
    · intro v
      rw [split_zero f htwo S hadd i a ha hai]
      change (∑ x ∈ K, Real.exp (-y * u * count f (insert i B) (x+v))) +
        (∑ x ∈ K, Real.exp (-y * u * count f (insert i B) (x+a+v))) = _
      have e := split_exp f K i hz B hnot (y*u) ((1+Real.exp (-y*u))^q)
        (by simpa only [neg_mul] using hZ) v
      have e0 := e 0
      have ea := e a
      simp only [add_zero,zero_add,← neg_mul] at e0 ea
      rw [e0,ea,← add_mul,pow_succ,mul_comm]
      by_cases hv : f i v = 0
      · simp [bit,map_add,hv,hai]
      · simp [bit,map_add,hv,two_ne hai hv,add_comm]

/-- The quotient partition-function bound. The additive register is
binary, the weights are nonnegative and every k-dimensional subspace
has at least u k total weight on the forms not identically zero there. -/
theorem laplace_le (htwo : ∀ x : V, x+x=0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (u : ℝ) (hu : 0 < u) (y : ℝ) (hy : 0 ≤ y)
    (q : ℕ) (S : Finset V) (h0 : 0 ∈ S) (hadd : ∀ x ∈ S, ∀ z ∈ S, x+z ∈ S)
    (hc : S.card = 2^q) (hcov : Covers f S w u) :
    ∑ x ∈ S, Real.exp (-y * mass f w x) ≤ (1+Real.exp (-y*u))^q := by
  classical
  let p := fun x => Real.exp (-y * mass f w x)
  let c := fun i => ∑ x ∈ S, p x * bit f i x
  have hn : ∀ i, 0 ≤ c i := by
    intro i
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (by unfold bit; split <;> norm_num)
  obtain ⟨B,_,_,hcost,hZ⟩ := greedy f htwo w hw u hu y q S h0 hadd hc hcov c hn
  have he₁ : ∑ i, w i * c i = ∑ x ∈ S, p x * mass f w x := by
    simp only [c, mass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have he₂ : ∑ i ∈ B, c i = ∑ x ∈ S, p x * count f B x := by
    simp only [c, count, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he₁,he₂] at hcost
  have hdiff : 0 ≤ ∑ x ∈ S, p x * (mass f w x - u * count f B x) := by
    rw [← sub_nonneg] at hcost
    simpa only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm u] using hcost
  have hz := hZ 0
  simp only [add_zero] at hz
  rw [← hz]
  calc
    _ = ∑ x ∈ S, p x := rfl
    _ ≤ ∑ x ∈ S, p x + y * ∑ x ∈ S, p x * (mass f w x - u * count f B x) :=
      le_add_of_nonneg_right (mul_nonneg hy hdiff)
    _ = ∑ x ∈ S, p x * (y * (mass f w x - u * count f B x) + 1) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ S, Real.exp (-y * u * count f B x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ ≤ p x * Real.exp (y * (mass f w x - u * count f B x)) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = _ := by
          unfold p
          rw [← Real.exp_add]
          congr 1
          ring

end TruthMines.Results.ReverseMagic.BinaryLaplace
