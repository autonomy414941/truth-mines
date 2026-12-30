module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.DyadicCover
public import TruthMines.Core.Verification.IntervalBnB
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! # Real semantics of the outward dyadic enclosures -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

abbrev S : ℝ := (67108864 : ℝ)

namespace I

def Holds (i : I) (x : ℝ) : Prop := (i.lo : ℝ) ≤ S*x ∧ S*x ≤ (i.hi : ℝ)

private theorem castScale : (scale : ℝ) = S := by norm_num [scale]

theorem le_floor {a b : ℤ} (h : 0 < b) :
    (↑(a/b) : ℝ) ≤ (a : ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast h : (0:ℝ) < b)]
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt h)

private theorem le_ceil {a b : ℤ} (h : 0 < b) :
    (a : ℝ)/b ≤ (↑(-((-a)/b)) : ℝ) := by
  have e := le_floor (a := -a) h
  push_cast at e ⊢
  rw [neg_div] at e
  exact neg_le_neg_iff.mp (by simpa using e)

theorem holds_int (n : ℤ) : (int n).Holds (n : ℝ) := by
  simp [Holds, int, castScale, mul_comm]

theorem holds_meet {i j : I} {x : ℝ} (hi : i.Holds x) (hj : j.Holds x) :
    (i.meet j).Holds x := by
  simpa [meet,Holds] using And.intro (max_le hi.1 hj.1) (le_min hi.2 hj.2)

theorem false_of_empty {i : I} {x : ℝ} (h : i.Holds x) (e : i.empty = true) : False := by
  have he : i.hi < i.lo := by simpa [empty] using e
  exact (not_le_of_gt (by exact_mod_cast he : (i.hi:ℝ) < i.lo)) (h.1.trans h.2)

theorem holds_add {i j : I} {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) :
    (i.add j).Holds (x+y) := by
  simpa [Holds,add,mul_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem holds_neg {i : I} {x : ℝ} (hx : i.Holds x) : i.neg.Holds (-x) := by
  simpa [Holds,neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem holds_sub {i j : I} {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) :
    (i.sub j).Holds (x-y) := by
  simpa [sub, sub_eq_add_neg] using holds_add hx (holds_neg hy)

theorem holds_smul {i : I} {x : ℝ} (hx : i.Holds x) (k : ℤ) :
    (i.smul k).Holds (k*x) := by
  rcases lt_or_ge k 0 with hk|hk
  · have hn : (k:ℝ) ≤ 0 := by exact_mod_cast hk.le
    simpa [Holds,smul,hk, mul_left_comm] using And.intro
      (mul_le_mul_of_nonpos_left hx.2 hn) (mul_le_mul_of_nonpos_left hx.1 hn)
  · have hn : (0:ℝ) ≤ k := by exact_mod_cast hk
    simpa [Holds,smul,not_lt.mpr hk,mul_left_comm] using And.intro
      (mul_le_mul_of_nonneg_left hx.1 hn) (mul_le_mul_of_nonneg_left hx.2 hn)

theorem holds_divide {i : I} {x : ℝ} (hx : i.Holds x) {k : ℤ} (hk : 0 < k) :
    (i.divide k).Holds (x/k) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  simpa only [Holds,divide,mul_div_assoc] using And.intro
    ((le_floor hk).trans (div_le_div_of_nonneg_right hx.1 hp.le))
    ((div_le_div_of_nonneg_right hx.2 hp.le).trans (le_ceil hk))

/-- Interpret unscaled integer endpoints in the existing rational interval API. -/
private def raw (i : I) : TruthMines.Core.Verification.IntervalBnB.Interval := ⟨i.lo,i.hi⟩

private theorem raw_holds {i : I} {x : ℝ} (hx : i.Holds x) :
    i.raw.Contains (S*x) := by simpa [raw, TruthMines.Core.Verification.IntervalBnB.Interval.Contains,Holds] using hx

theorem holds_mul {i j : I} {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) :
    (i.mul j).Holds (x*y) := by
  have h := TruthMines.Core.Verification.IntervalBnB.Interval.contains_mul (raw_holds hx) (raw_holds hy)
  simp only [TruthMines.Core.Verification.IntervalBnB.Interval.Contains,TruthMines.Core.Verification.IntervalBnB.Interval.mul,raw] at h
  push_cast at h
  let t : I := ⟨min (min (i.lo*j.lo) (i.lo*j.hi)) (min (i.hi*j.lo) (i.hi*j.hi)),
    max (max (i.lo*j.lo) (i.lo*j.hi)) (max (i.hi*j.lo) (i.hi*j.hi))⟩
  have ht : t.Holds (S*(x*y)) := by
    simpa [t,Holds,mul_assoc,mul_left_comm,or_assoc] using h
  have hh := holds_divide ht (k := scale) (by norm_num [scale])
  simpa [t,mul,castScale] using hh

theorem holds_sq {i : I} {x : ℝ} (hx : i.Holds x) : i.sq.Holds (x^2) := by
  have h := TruthMines.Core.Verification.IntervalBnB.Interval.contains_sq (raw_holds hx)
  simp only [TruthMines.Core.Verification.IntervalBnB.Interval.Contains,TruthMines.Core.Verification.IntervalBnB.Interval.sq,raw] at h
  push_cast at h
  let t : I := ⟨(max 0 (max i.lo (-i.hi)))^2, (max (-i.lo) i.hi)^2⟩
  have ht : t.Holds (S*x^2) := by
    simpa [t,Holds,mul_pow,pow_two,mul_assoc,mul_left_comm] using h
  have hh := holds_divide ht (k := scale) (by norm_num [scale])
  simpa [sq,t,pow_two,castScale] using hh

private theorem ediv_lower {a b : ℤ} {u v : ℝ} (hb : 0 < b)
    (ha : (a:ℝ) ≤ u) (hv : 0 < v)
    (h : (a:ℝ) * v ≤ u * (b:ℝ)) :
    (↑(a/b) : ℝ) ≤ u/v :=
  (le_floor hb).trans ((div_le_div_iff₀ (by exact_mod_cast hb) hv).2 h)

theorem holds_quot {i j : I} {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y)
    (hj : 0 < j.lo) : (i.quot j).Holds (x/y) := by
  have jl : (0:ℝ) < j.lo := by exact_mod_cast hj
  have ju : j.lo ≤ j.hi := by exact_mod_cast hy.1.trans hy.2
  have yy : 0 < y := by nlinarith [jl.trans_le hy.1]
  have sy : 0 < S*y := mul_pos (by norm_num) yy
  have el {a b : ℤ} {v : ℝ} (hb : 0 < b) (ha : (a:ℝ) ≤ S*v)
      (h : (a:ℝ)*(S*y) ≤ (S*v)*(b:ℝ)) :
      (↑((a*scale)/b) : ℝ) ≤ S*(v/y) := by
    have e := le_floor (a := a*scale) hb
    push_cast at e; rw [castScale] at e
    apply e.trans
    rw [← mul_div_assoc, div_le_div_iff₀ (by exact_mod_cast hb) yy]
    linarith [show (a:ℝ)*S*y = (a:ℝ)*(S*y) by ring]
  constructor
  · by_cases hneg : i.lo < 0
    · simp only [quot,if_pos hneg]
      exact el hj hx.1 ((mul_le_mul_of_nonpos_left hy.1 (by exact_mod_cast hneg.le)).trans
        (mul_le_mul_of_nonneg_right hx.1 jl.le))
    · simp only [quot,if_neg hneg]
      exact el (hj.trans_le ju) hx.1 ((mul_le_mul_of_nonneg_left hy.2 (by exact_mod_cast not_lt.mp hneg)).trans
        (mul_le_mul_of_nonneg_right hx.1 (jl.le.trans (by exact_mod_cast ju))))
  · have hh : (↑(-i.hi) : ℝ) ≤ S*(-x) := by push_cast; linarith [hx.2]
    by_cases hneg : i.hi < 0
    · have e := el (a := -i.hi) (hj.trans_le ju) hh
        ((mul_le_mul_of_nonneg_left hy.2 (by push_cast; exact neg_nonneg.mpr (by exact_mod_cast hneg.le))).trans
        (mul_le_mul_of_nonneg_right hh (jl.le.trans (by exact_mod_cast ju))))
      simpa [quot,hneg,neg_mul,neg_div] using neg_le_neg e
    · have e := el (a := -i.hi) hj hh
        ((mul_le_mul_of_nonpos_left hy.1 (by push_cast; exact neg_nonpos.mpr (by exact_mod_cast not_lt.mp hneg))).trans
        (mul_le_mul_of_nonneg_right hh jl.le))
      simpa [quot,hneg,neg_mul,neg_div] using neg_le_neg e

theorem certifiedRoot_eq (n : ℕ) : certifiedRoot n = n.sqrt := by
  let r := rootGuess n 5 (1 <<< (n.log2 / 2 + 1))
  change (if r*r ≤ n && n < (r+1)*(r+1) then r else n.sqrt) = n.sqrt
  split
  · rename_i he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact le_antisymm (Nat.le_sqrt.mpr he.1)
      (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr he.2))
  · rfl

theorem holds_root {i : I} {x : ℝ} (hx : i.Holds x) (hp : 0 ≤ x) :
    i.root.Holds (Real.sqrt x) := by
  have hs : (0:ℝ) ≤ S*Real.sqrt x := by positivity
  have hu : 0 ≤ i.hi := by exact_mod_cast (mul_nonneg (by norm_num : (0:ℝ) ≤ S) hp).trans hx.2
  simp only [Holds,root,certifiedRoot_eq]
  change ((i.lo*scale).toNat.sqrt : ℝ) ≤ S*Real.sqrt x ∧
    S*Real.sqrt x ≤ ((Int.ofNat (i.hi*scale).toNat.sqrt + 1 : ℤ) : ℝ)
  constructor
  · by_cases lo : 0 ≤ i.lo
    · have he := Nat.sqrt_le' (i.lo*scale).toNat
      have ht : (↑(i.lo*scale).toNat : ℝ) = (i.lo : ℝ)*S := by
        rw [← castScale, ← Int.cast_mul]
        exact_mod_cast (Int.toNat_of_nonneg (mul_nonneg lo (by decide : 0 ≤ scale)))
      have k : (↑(i.lo*scale).toNat.sqrt : ℝ)^2 ≤ ↑(i.lo*scale).toNat := by exact_mod_cast he
      rw [ht] at k
      exact (sq_le_sq₀ (by positivity) hs).mp (by nlinarith [Real.sq_sqrt hp, hx.1])
    · have hn : i.lo*scale ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge lo) (by decide)
      simpa [Int.toNat_eq_zero.mpr hn] using hs
  · have he := Nat.lt_succ_sqrt' (i.hi*scale).toNat
    have ht : (↑(i.hi*scale).toNat : ℝ) = (i.hi : ℝ)*S := by
      rw [← castScale, ← Int.cast_mul]
      exact_mod_cast (Int.toNat_of_nonneg (mul_nonneg hu (by decide : 0 ≤ scale)))
    have k : (↑(i.hi*scale).toNat : ℝ) < ((↑(i.hi*scale).toNat.sqrt : ℝ)+1)^2 := by exact_mod_cast he
    rw [ht] at k
    rw [Int.cast_add,Int.cast_one]
    change S*Real.sqrt x ≤ ((i.hi*scale).toNat.sqrt : ℝ)+1
    exact (sq_le_sq₀ hs (by positivity)).mp (by nlinarith [Real.sq_sqrt hp,hx.2])

end I
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
