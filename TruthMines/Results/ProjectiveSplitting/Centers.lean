module

public import TruthMines.Results.ProjectiveSplitting.Twist

/-!
# Centers for the real inverse tree

Two distinct nonsquare residues are represented by integers near p²/2.
The margins on both sides make all real fibers stay in (0,p²).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic
open scoped Classical
attribute [local instance] primes_fact

def center (p : ℕ) (r : ZMod p) := p*(p/2)+r.val

structure Inside (p m : ℕ) : Prop where
  lower : 0 < (m:ℝ)
  upper : (m:ℝ) < (p:ℝ)^2
  left : (p:ℝ)^3 ≤ (m:ℝ)^2
  right : (p:ℝ)^3 ≤ ((p:ℝ)^2-m)^2

private lemma big_square {p a : ℝ} (hp : 6 ≤ p) (ha : p*(p-1) ≤ 2*a) : p^3 ≤ a^2 := by
  have hh : 4*p ≤ (p-1)^2 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left hh (sq_nonneg p)
  have hd := pow_le_pow_left₀ (by nlinarith : 0 ≤ p*(p-1)) ha 2
  nlinarith

private lemma inside_center {p : ℕ} (hp : 5 ≤ p) (ht : 2*(p/2) = p-1)
    (r : ZMod p) (hr : r^(p/2) = -1) : Inside p (center p r) := by
  by_cases hp5 : p = 5
  · subst p
    have H : ∀ s : ZMod 5, s^(5/2) = -1 → center 5 s = 12 ∨ center 5 s = 13 := by decide
    rcases H r hr with hh|hh <;> rw [hh] <;> constructor <;> norm_num
  have hp6 : 6 ≤ (p:ℝ) := by exact_mod_cast (show 6 ≤ p by omega)
  have hp0 : 0 < (p:ℝ) := by linarith
  have htu : 2*((p/2 : ℕ):ℝ) = (p:ℝ)-1 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) ht
    simpa [Nat.cast_sub (show 1 ≤ p by omega)] using h
  have hm : 2*(center p r:ℝ) = p*(p-1:ℝ)+2*r.val := by
    rw [center,Nat.cast_add,Nat.cast_mul]
    linear_combination (p:ℝ)*htu
  have : NeZero p := ⟨by omega⟩
  have hr' : (r.val : ℝ) < p := by exact_mod_cast r.val_lt
  have hl := Nat.cast_nonneg (α := ℝ) r.val
  exact ⟨by nlinarith,by nlinarith,big_square hp6 (by nlinarith),big_square hp6 (by nlinarith)⟩

structure Centers (p : Nat.Primes) (m n : ℕ) : Prop where
  first : Inside p.val m
  second : Inside p.val n
  firstClass : (m : ZMod p.val)^(p.val/2) = -1
  secondClass : (n : ZMod p.val)^(p.val/2) = -1
  distinct : (m : ZMod p.val) ≠ n

lemma centers_exist {p : Nat.Primes} {e : A} (h : Twist p e) : ∃ m n, Centers p m n := by
  have hp := h.large
  obtain ⟨⟨q,σ⟩,hq⟩ := Emb.base_surjective (L := A) (some p)
  change q = some p at hq
  subst q
  obtain ⟨a,_,ha⟩ := h.local σ
  let r := PadicInt.toZMod a
  let s := (2:ZMod p.val)^2 * r
  have hr : r ^ (p.val/2) = -1 := ha
  have hn (k : ℕ) (hk : 0 < k) (hl : k < p.val) : (k : ZMod p.val) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff k p.val).mp (Nat.not_dvd_of_pos_of_lt hk hl)
  have h2 : (2:ZMod p.val) ≠ 0 := by simpa only [Nat.cast_ofNat] using hn 2 (by decide) (by omega)
  have hs : s ^ (p.val/2) = -1 := by
    unfold s
    rw [mul_pow,← pow_mul,h.twice,ZMod.pow_card_sub_one_eq_one h2,one_mul,hr]
  have hne : r ≠ s := by
    intro he
    have hh : (2:ZMod p.val)^2 = 1 :=
      mul_right_cancel₀ (euler_ne hr) (he.symm.trans (one_mul r).symm)
    apply hn 3 (by decide) (by omega)
    norm_num
    linear_combination hh
  refine ⟨center p.val r,center p.val s,inside_center hp h.twice r hr,
    inside_center hp h.twice s hs,?_,?_,?_⟩
  · simpa [center] using hr
  · simpa [center] using hs
  · simpa [center] using hne

end TruthMines.Results.ProjectiveSplitting
