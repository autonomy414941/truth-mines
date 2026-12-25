module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-! The two signs of a low-degree root-of-unity filter. For the negative
sign we use the complement of the n-th roots among the 11n-th roots.
This is the positive-multiplicity replacement in §3 of Du. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Polynomial

abbrev AC := AlgebraicClosure ℚ

def inc : AC →ₐ[ℚ] ℂ := IsAlgClosed.lift

def roots (n : ℕ) := nthRootsFinset n (1:AC)

def moment (j : ℕ) (s : Multiset AC) : ℂ := (s.map (fun x => (inc x)^j)).sum

theorem map_of_perm {α : Type} (s : Finset α) (f : α → α)
    (hs : ∀ x ∈ s, f x ∈ s) (hi : Set.InjOn f s) : s.val.map f = s.val := by
  classical
  have he : s.image f = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_iff.mpr hi).symm.le
    exact Finset.image_subset_iff.mpr hs
  have hh : (s.val.map f).Nodup := Multiset.Nodup.map_on
    (fun _ hx _ hy heq => hi hx hy heq) s.nodup
  simpa only [Finset.image_val,Multiset.dedup_eq_self.mpr hh] using congrArg Finset.val he

theorem roots_moment {n : ℕ} (hn : 0 < n) (j : ℕ) :
    moment j (roots n).val = if n ∣ j then (n:ℂ) else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot AC n
  by_cases hd : n ∣ j
  · rw [ite_eq_left hd]
    change ∑ y ∈ roots n, inc y ^ j = _
    have hh : ∀ y ∈ roots n, inc y ^ j = 1 := by
      intro y hy
      obtain ⟨k,rfl⟩ := hd
      rw [←map_pow,pow_mul,(mem_nthRootsFinset hn _).mp hy,one_pow,map_one]
    rw [Finset.sum_congr rfl hh,Finset.sum_const]
    simp [roots,hx.card_nthRootsFinset]
  rw [ite_eq_right hd]
  have hm : (roots n).val.map (fun y => x*y) = (roots n).val := by
    apply map_of_perm
    · intro y hy
      apply (mem_nthRootsFinset hn _).mpr
      rw [mul_pow,hx.pow_eq_one,(mem_nthRootsFinset hn _).mp hy,one_mul]
    exact (mul_right_injective₀ (hx.ne_zero hn.ne')).injOn
  have he : (inc x ^ j - 1) * moment j (roots n).val = 0 := by
    have hh := congrArg (moment j) hm
    simp only [moment,Multiset.map_map,Function.comp_def,map_mul,mul_pow,
      Multiset.sum_map_mul_left] at hh
    rw [sub_mul,one_mul,sub_eq_zero]
    exact hh
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by
    rw [←map_pow]
    intro heq
    apply hd
    exact (hx.pow_eq_one_iff_dvd _).mp (inc.injective (heq.trans (map_one inc).symm))))

def positiveRoots (n : ℕ) := (roots n).val

open scoped Classical in
def negativeRoots (n : ℕ) := (roots (11*n) \ roots n).val

theorem complementary {n : ℕ} (hn : 0 < n) :
    negativeRoots n + positiveRoots n = positiveRoots (11*n) := by
  classical
  have hs : roots n ⊆ roots (11*n) := by
    intro x hx
    apply (mem_nthRootsFinset (by omega : 0 < 11*n) _).mpr
    rw [mul_comm,pow_mul,(mem_nthRootsFinset hn _).mp hx,one_pow]
  unfold negativeRoots positiveRoots
  rw [Finset.sdiff_val,tsub_add_cancel_of_le]
  exact Finset.val_le_iff.mpr hs

theorem moment_add (j : ℕ) (s t : Multiset AC) :
    moment j (s+t) = moment j s + moment j t := by simp [moment]

theorem moment_copies (j n : ℕ) (s : Multiset AC) :
    moment j (n • s) = n * moment j s := by
  simp only [moment,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]

theorem negative_moment {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hj' : j ≤ 8) :
    moment j (negativeRoots n) = -(if n ∣ j then (n:ℂ) else 0) := by
  have h := congrArg (moment j) (complementary hn)
  have he : ¬ 11*n ∣ j := fun hd => by have := Nat.le_of_dvd hj hd; omega
  rw [moment_add,positiveRoots,positiveRoots,roots_moment hn,roots_moment (by omega),ite_eq_right he] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Injective on each odd order subgroup of roots of unity. -/
def Reindexes (f : AC → AC) : Prop :=
  ∀ n : ℕ, Odd n → ∀ x y, x^n = 1 → y^n = 1 → f x = f y → x = y

theorem Reindexes.square : Reindexes (fun x => x^2) := by
  rintro _ ⟨k,rfl⟩ x y hx hy he
  change x^2 = y^2 at he
  calc x = (x^2)^(k+1) := by rw [←pow_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ,hx,one_mul]
       _ = (y^2)^(k+1) := by rw [he]
       _ = y := by rw [←pow_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ,hy,one_mul]

theorem stable_roots {f : AC → AC} (h : Reindexes f)
    (hp : ∀ x n, x^(n:ℕ) = 1 → (f x)^n = 1) {n : ℕ} (hn : Odd n) :
    (positiveRoots n).map f = positiveRoots n ∧ (negativeRoots n).map f = negativeRoots n := by
  have aux (r : ℕ) (hr : Odd r) : (positiveRoots r).map f = positiveRoots r := by
    have hpos : 0 < r := by obtain ⟨k,hk⟩ := hr; omega
    apply map_of_perm
    · intro y hy
      exact (mem_nthRootsFinset hpos _).mpr (hp y _ ((mem_nthRootsFinset hpos _).mp hy))
    intro x hx y hy
    exact h r hr x y ((mem_nthRootsFinset hpos _).mp hx) ((mem_nthRootsFinset hpos _).mp hy)
  refine ⟨aux _ hn, add_right_cancel (b := positiveRoots n) ?_⟩
  rw [←aux _ hn,←Multiset.map_add,complementary (by obtain ⟨k,hk⟩ := hn; omega),
    aux _ ((by decide : Odd 11).mul hn),aux _ hn,complementary (by obtain ⟨k,hk⟩ := hn; omega)]

theorem positive_unit {n : ℕ} (hn : 0 < n) (x : AC) (hx : x ∈ positiveRoots n) :
    ‖inc x‖ = 1 := by
  exact Complex.norm_eq_one_of_pow_eq_one
    (by rw [←map_pow,(mem_nthRootsFinset hn _).mp hx,map_one]) hn.ne'

theorem negative_unit {n : ℕ} (hn : 0 < n) (x : AC) (hx : x ∈ negativeRoots n) :
    ‖inc x‖ = 1 := by
  apply positive_unit (by omega : 0 < 11*n)
  rw [←complementary hn,Multiset.mem_add]
  exact .inl hx

end TruthMines.Results.StrictStability
