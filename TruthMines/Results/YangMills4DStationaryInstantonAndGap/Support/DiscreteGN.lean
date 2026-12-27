/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A mixed-axis lattice Gagliardo–Nirenberg estimate, using two-ended
telescoping (Ilyin–Laptev–Zelik, arXiv:1407.0675, (1.1)). -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap
namespace DiscreteGN

open scoped BigOperators
open Filter

noncomputable def sqSum {α : Type*} (f : α → ℝ) : ℝ := ∑' x, f x ^ 2

theorem sqSum_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ sqSum f :=
  tsum_nonneg fun _ => sq_nonneg _

theorem sqSum_equiv {α β : Type*} (e : α ≃ β) (f : β → ℝ) :
    sqSum (f ∘ e) = sqSum f :=
  Equiv.tsum_eq e (fun x => f x ^ 2)

theorem summable_sq_equiv {α β : Type*} (e : α ≃ β) {f : β → ℝ}
    (hf : Summable fun x => f x ^ 2) : Summable fun x => (f (e x)) ^ 2 :=
  e.summable_iff.mpr hf

theorem summable_sq_sub {α : Type*} {f g : α → ℝ}
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    Summable fun x => (f x - g x) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun x => show (f x - g x)^2 ≤ 2*(f x^2+g x^2) by nlinarith [sq_nonneg (f x+g x)])
    ((hf.add hg).mul_left 2)

theorem summable_sq_add {α : Type*} {f g : α → ℝ}
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    Summable fun x => (f x + g x) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun x => show (f x + g x)^2 ≤ 2*(f x^2+g x^2) by nlinarith [sq_nonneg (f x-g x)])
    ((hf.add hg).mul_left 2)

theorem sqSum_add_le {α : Type*} {f g : α → ℝ}
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    sqSum (fun x => f x+g x) ≤ 2*(sqSum f+sqSum g) := by
  unfold sqSum
  have h := (summable_sq_add hf hg).tsum_le_tsum
    (fun x => show (f x+g x)^2 ≤ 2*(f x^2+g x^2) by nlinarith [sq_nonneg (f x-g x)])
    ((hf.add hg).mul_left 2)
  simpa [tsum_mul_left, Summable.tsum_add hf hg] using h

theorem cauchy_nonneg {α : Type*} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    Summable (fun x => f x*g x) ∧
      (∑' x, f x*g x) ≤ Real.sqrt (sqSum f)*Real.sqrt (sqSum g) := by
  have hsum : Summable fun x => f x*g x :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hf0 x) (hg0 x))
      (fun x => show f x*g x ≤ (f x^2+g x^2)/2 by nlinarith [sq_nonneg (f x-g x)])
      ((hf.add hg).div_const 2)
  refine ⟨hsum, hsum.tsum_le_of_sum_le (fun s => ?_)⟩
  refine (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (hf.sum_le_tsum s (fun _ _ => sq_nonneg _)))
    (Real.sqrt_le_sqrt (hg.sum_le_tsum s (fun _ _ => sq_nonneg _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem sqNorm_reverse {α : Type*} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    (Real.sqrt (sqSum f) - Real.sqrt (sqSum g)) ^ 2 ≤ sqSum (fun x => f x-g x) := by
  obtain ⟨hs, hcs⟩ := cauchy_nonneg hf0 hg0 hf hg
  have hdiff : sqSum (fun x => f x-g x) = sqSum f+sqSum g-2*(∑' x, f x*g x) := by
    unfold sqSum
    rw [show (fun x => (f x-g x)^2) = fun x => f x^2+g x^2-2*(f x*g x) by funext x; ring,
      Summable.tsum_sub (hf.add hg) (hs.mul_left 2), Summable.tsum_add hf hg, tsum_mul_left]
  rw [hdiff]
  nlinarith [Real.sq_sqrt (sqSum_nonneg f), Real.sq_sqrt (sqSum_nonneg g)]

def intDiff (v : ℤ → ℝ) (n : ℤ) : ℝ := v (n+1) - v n

theorem summable_intDiff {v : ℤ → ℝ} (hv : Summable fun n => v n^2) :
    Summable fun n => intDiff v n^2 := by
  exact summable_sq_sub (summable_sq_equiv (Equiv.addRight (1 : ℤ)) hv) hv

set_option maxHeartbeats 800000 in
theorem intVariation_lower {v : ℤ → ℝ} (hv : Summable fun n => v n^2) (t : ℤ) :
    2*v t^2 ≤ ∑' n : ℤ, |v (n+1)^2-v n^2| := by
  let a (n : ℤ) := v n^2
  let d (n : ℤ) := a (n+1)-a n
  have ha : Summable a := hv
  have haS : Summable fun n => a (n+1) := (Equiv.addRight (1:ℤ)).summable_iff.mpr ha
  have hd : Summable d := haS.sub ha
  have habs : Summable fun n => |d n| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => by apply abs_le.mpr; dsimp[d,a]; constructor <;> nlinarith [sq_nonneg (v (n+1)), sq_nonneg (v n)])
      (haS.add ha)
  let l (n : ℤ) := if n<t then a n else 0
  let lS (n : ℤ) := if n≤t then a n else 0
  have hl : Summable l := Summable.of_nonneg_of_le
    (fun n => by dsimp[l,a]; split <;> positivity) (fun n => by dsimp[l,a]; split; exact le_rfl; positivity) ha
  have hlS : Summable lS := Summable.of_nonneg_of_le
    (fun n => by dsimp[lS,a]; split <;> positivity) (fun n => by dsimp[lS,a]; split; exact le_rfl; positivity) ha
  have hcut : ∀ n, lS n = l n + (if n=t then a t else 0) := by
    intro n
    dsimp[l,lS]
    by_cases h : n<t
    · simp [h, le_of_lt h, ne_of_lt h]
    · by_cases he : n=t
      · subst n; simp
      · have hn : ¬ n≤t := by omega
        simp [h,he,hn]
  have hcutSum : (∑' n, lS n) = (∑' n, l n) + a t := by
    simp_rw [hcut]
    rw [Summable.tsum_add hl (hasSum_ite_eq t (a t)).summable, tsum_ite_eq]
  let dl (n : ℤ) := if n<t then d n else 0
  let dr (n : ℤ) := if n<t then 0 else d n
  have hshift : (∑' n, lS (n+1)) = ∑' n, lS n := Equiv.tsum_eq (Equiv.addRight (1:ℤ)) lS
  have hlSh : Summable fun n => lS (n+1) := (Equiv.addRight (1:ℤ)).summable_iff.mpr hlS
  have hdl_eq : dl = fun n => lS (n+1)-l n := by
    funext n
    have he : n+1≤t ↔ n<t := by omega
    simp [dl, d, lS, l, he]; split <;> ring
  have hdl : Summable dl := by rw [hdl_eq]; exact hlSh.sub hl
  have hdlSum : (∑' n, dl n) = a t := by
    rw [hdl_eq, Summable.tsum_sub hlSh hl, hshift, hcutSum]; ring
  have hdr_eq : dr = fun n => d n-dl n := by funext n; simp [dr,dl]; split <;> ring
  have hdr : Summable dr := by rw [hdr_eq]; exact hd.sub hdl
  have hdSum : (∑' n, d n) = 0 := by
    have he : (∑' n : ℤ, a (n+1)) = ∑' n, a n := Equiv.tsum_eq (Equiv.addRight (1:ℤ)) a
    dsimp[d]; rw [Summable.tsum_sub haS ha, he]; ring
  have hdrSum : (∑' n, dr n) = -a t := by rw [hdr_eq, Summable.tsum_sub hd hdl, hdSum, hdlSum, zero_sub]
  have hlabs : Summable fun n => |dl n| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by dsimp[dl]; split <;> simp) habs
  have hrabs : Summable fun n => |dr n| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by dsimp[dr]; split <;> simp) habs
  have hleft := hdl.tsum_le_tsum (fun n => le_abs_self (dl n)) hlabs
  have hright := hdr.neg.tsum_le_tsum (fun n => neg_le_abs (dr n)) hrabs
  rw [hdlSum] at hleft
  rw [tsum_neg, hdrSum, neg_neg] at hright
  have hsplit : (∑' n, |d n|) = (∑' n, |dl n|) + (∑' n, |dr n|) := by
    rw [← Summable.tsum_add hlabs hrabs]
    exact tsum_congr fun n => by simp [dl,dr]; split <;> simp
  change 2*a t ≤ ∑' n, |d n|
  rw [hsplit]
  linarith

theorem intPoint_le {v : ℤ → ℝ} (hv : Summable fun n => v n^2) (t : ℤ) :
    v t^2 ≤ Real.sqrt (sqSum v) * Real.sqrt (sqSum (intDiff v)) := by
  let f (n : ℤ) := |v (n+1) + v n|
  let g (n : ℤ) := |intDiff v n|
  have hvS : Summable (fun n : ℤ => v (n+1)^2) := summable_sq_equiv (Equiv.addRight (1:ℤ)) hv
  have hf : Summable fun n => f n^2 := by
    simpa [f, sq_abs] using summable_sq_add hvS hv
  have hg : Summable fun n => g n^2 := by simpa [g,sq_abs] using summable_intDiff hv
  obtain ⟨_,hcs⟩ := cauchy_nonneg (fun n => abs_nonneg _) (fun n => abs_nonneg _) hf hg
  have hF : sqSum f ≤ 4*sqSum v := by
    have he : sqSum (fun n => v (n+1)) = sqSum v := sqSum_equiv (Equiv.addRight (1:ℤ)) v
    have hh := sqSum_add_le hvS hv
    rw [he] at hh
    have heq : sqSum f = sqSum (fun n => v (n+1)+v n) := by unfold sqSum; simp [f,sq_abs]
    rw [heq]; linarith
  have hG : sqSum g = sqSum (intDiff v) := by unfold sqSum; simp [g,sq_abs]
  have hdiff : 2*v t^2 ≤ ∑' n, f n*g n := by
    refine (intVariation_lower hv t).trans_eq ?_
    apply tsum_congr
    intro n
    rw [show v (n+1)^2-v n^2 = (v (n+1)+v n)*(v (n+1)-v n) by ring, abs_mul]
    rfl
  have hS : Real.sqrt (4*sqSum v) = 2*Real.sqrt (sqSum v) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4:ℝ)=2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  have hh := (hdiff.trans hcs).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg (sqSum g)))
  rw [hS,hG] at hh
  linarith


theorem sqSum_fibers {α β : Type*} {f : α × β → ℝ}
    (hf : Summable fun x => f x^2) :
    (∀ a, Summable fun b => f (a,b)^2) ∧
    Summable (fun a => sqSum (fun b => f (a,b))) ∧
    (∑' a, sqSum (fun b => f (a,b))) = sqSum f := by
  obtain ⟨h1,h2⟩ := (summable_prod_of_nonneg (f := fun x : α×β => f x^2)
    (fun _ => sq_nonneg _)).mp hf
  exact ⟨h1,h2,(hf.tsum_prod' h1).symm⟩

abbrev L2 := ℤ × ℤ
def step1 (x : L2) : L2 := (x.1+1,x.2)
def step2 (x : L2) : L2 := (x.1,x.2+1)
def step1Equiv : L2 ≃ L2 := Equiv.prodCongr (Equiv.addRight (1:ℤ)) (Equiv.refl ℤ)
def step2Equiv : L2 ≃ L2 := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1:ℤ))
def pairDiff1 (v : L2 → ℝ) (x : L2) : ℝ := v (step1 x)-v x
def pairDiff2 (v : L2 → ℝ) (x : L2) : ℝ := v (step2 x)-v x

theorem summable_pairDiff1 {v : L2 → ℝ} (hv : Summable fun x => v x^2) :
    Summable fun x => pairDiff1 v x^2 :=
  summable_sq_sub (summable_sq_equiv step1Equiv hv) hv
theorem summable_pairDiff2 {v : L2 → ℝ} (hv : Summable fun x => v x^2) :
    Summable fun x => pairDiff2 v x^2 :=
  summable_sq_sub (summable_sq_equiv step2Equiv hv) hv

noncomputable def rowBound (v : L2 → ℝ) (x : ℤ) : ℝ :=
  Real.sqrt (sqSum (fun y => v (x,y))) *
    Real.sqrt (sqSum (intDiff (fun y => v (x,y))))

theorem rowBound_nonneg (v : L2 → ℝ) (x : ℤ) : 0 ≤ rowBound v x := by
  unfold rowBound; positivity

theorem rowBound_le {v : L2 → ℝ} (hv : Summable fun x => v x^2) :
    Summable (rowBound v) ∧
    (∑' x, rowBound v x) ≤ Real.sqrt (sqSum v)*Real.sqrt (sqSum (pairDiff2 v)) := by
  obtain ⟨h1,h2,h3⟩ := sqSum_fibers hv
  obtain ⟨hs1,hs2,hs3⟩ := sqSum_fibers (summable_pairDiff2 hv)
  let f (x : ℤ) := Real.sqrt (sqSum (fun y => v (x,y)))
  let g (x : ℤ) := Real.sqrt (sqSum (intDiff (fun y => v (x,y))))
  have hf_eq : ∀ x, f x^2 = sqSum (fun y => v (x,y)) :=
    fun x => Real.sq_sqrt (sqSum_nonneg _)
  have hg_eq : ∀ x, g x^2 = sqSum (fun y => pairDiff2 v (x,y)) :=
    fun x => Real.sq_sqrt (sqSum_nonneg _)
  obtain ⟨hs,hc⟩ := cauchy_nonneg (f := f) (g := g)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (h2.congr fun x => (hf_eq x).symm) (hs2.congr fun x => (hg_eq x).symm)
  refine ⟨hs,?_⟩
  have hF : sqSum f = sqSum v := by unfold sqSum; simp_rw [hf_eq]; exact h3
  have hG : sqSum g = sqSum (pairDiff2 v) := by unfold sqSum; simp_rw [hg_eq]; exact hs3
  rwa [hF,hG] at hc

/-- Discrete two-dimensional Ladyzhenskaya bound, from the two coordinate lines. -/
theorem ladyzhenskaya2 {v : L2 → ℝ} (hv : Summable fun x => v x^2) :
    Summable (fun x => v x^4) ∧
      (∑' x, v x^4) ≤ sqSum v*(sqSum (pairDiff1 v)+sqSum (pairDiff2 v))/2 := by
  let w : L2 → ℝ := v ∘ Equiv.prodComm ℤ ℤ
  have hw : Summable fun x => w x^2 := summable_sq_equiv (Equiv.prodComm ℤ ℤ) hv
  have hW : sqSum w = sqSum v := sqSum_equiv _ _
  have hD : sqSum (pairDiff2 w) = sqSum (pairDiff1 v) := by
    rw [show pairDiff2 w = pairDiff1 v ∘ Equiv.prodComm ℤ ℤ by funext x; rfl]
    exact sqSum_equiv _ _
  obtain ⟨hr,hrle⟩ := rowBound_le hv
  obtain ⟨hc,hcle⟩ := rowBound_le hw
  have hpt (x : L2) : v x^4 ≤ rowBound v x.1 * rowBound w x.2 := by
    have h1 := intPoint_le ((sqSum_fibers hv).1 x.1) x.2
    have h2 := intPoint_le ((sqSum_fibers hw).1 x.2) x.1
    change v x^2 ≤ rowBound v x.1 at h1
    change v x^2 ≤ rowBound w x.2 at h2
    calc
      v x^4 = v x^2 * v x^2 := by ring
      _ ≤ _ := mul_le_mul h1 h2 (sq_nonneg _) (rowBound_nonneg _ _)
  have hprod := hr.mul_of_nonneg hc (rowBound_nonneg v) (rowBound_nonneg w)
  have hs : Summable fun x => v x^4 :=
    Summable.of_nonneg_of_le (fun x => by positivity)
      hpt hprod
  refine ⟨hs,?_⟩
  have hb := hs.tsum_le_tsum hpt hprod
  have hsprod : (∑' x : L2, rowBound v x.1 * rowBound w x.2) =
      (∑' x, rowBound v x) * (∑' y, rowBound w y) := by
    rw [hprod.tsum_prod' (fun x => hc.mul_left (rowBound v x))]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
  rw [hsprod] at hb
  rw [hW,hD] at hcle
  have hmul := mul_le_mul hrle hcle (tsum_nonneg (rowBound_nonneg w))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hfin : Real.sqrt (sqSum v)*Real.sqrt (sqSum (pairDiff2 v)) *
      (Real.sqrt (sqSum v)*Real.sqrt (sqSum (pairDiff1 v))) ≤
      sqSum v*(sqSum (pairDiff1 v)+sqSum (pairDiff2 v))/2 := by
    have hs1 := Real.sq_sqrt (sqSum_nonneg (pairDiff1 v))
    have hs2 := Real.sq_sqrt (sqSum_nonneg (pairDiff2 v))
    have hroot := Real.sq_sqrt (sqSum_nonneg v)
    have hmid : Real.sqrt (sqSum (pairDiff2 v))*Real.sqrt (sqSum (pairDiff1 v)) ≤
        (sqSum (pairDiff1 v)+sqSum (pairDiff2 v))/2 := by
      nlinarith [sq_nonneg (Real.sqrt (sqSum (pairDiff1 v))-Real.sqrt (sqSum (pairDiff2 v)))]
    calc
      _ = sqSum v*(Real.sqrt (sqSum (pairDiff2 v))*Real.sqrt (sqSum (pairDiff1 v))) := by
        calc
          _ = Real.sqrt (sqSum v)^2 * (Real.sqrt (sqSum (pairDiff2 v))*Real.sqrt (sqSum (pairDiff1 v))) := by ring
          _ = _ := by rw [hroot]
      _ ≤ _ := by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hmid (sqSum_nonneg v)
  exact (hb.trans hmul).trans hfin

end DiscreteGN
end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
