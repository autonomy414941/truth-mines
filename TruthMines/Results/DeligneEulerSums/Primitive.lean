module

public import TruthMines.Results.DeligneEulerSums.Density

/-!
# The one-letter part of a primitive shuffle functional

At the first weight of displacement the difference of two group-like
points is primitive. Its entries containing one Y are integer multiples
of the entry with the Y on the far right.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.Curves Series
open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Actor

variable {A B f : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {n i j : ℕ} {a : ℂ} {s : Γ}

structure Primitive (n : ℕ) (f : Series₂) : Prop where
  ord : f.OrderGE n
  primitive (u v : List Bool) : u ≠ [] → v ≠ [] → u.length + v.length = n →
    shuffleSum f u v = 0

theorem Shift.primitive (k : Shift r) (hb : IsShuffle B)
    (hs : (k.D s).OrderGE n) (hp : IsShuffle (k.point B s)) :
    Primitive n (k.D s) where
  ord := hs
  primitive u v hu hv h := by
    have eq (w : List Bool) (hw : w.length < n) : k.point B s w = B w := by
      rw [← sub_eq_zero, k.initial hb.nil hs hw.le, hs w hw, mul_zero]
    have sum : shuffleSum (k.point B s) u v =
        shuffleSum (fun w => B w + period^n * k.D s w) u v := by
      refine shuffleSum_congr fun w hw => ?_
      have e := (length_of_mem_shuffles hw).trans h
      rw [add_comm, ← sub_eq_iff_eq_add, k.initial hb.nil hs e.le, e]
    have hu' := List.length_pos_iff.mpr hu
    have hv' := List.length_pos_iff.mpr hv
    rw [shuffleSum_add, shuffleSum_mul_left, hp.shuffle, hb.shuffle, eq u (by omega),
      eq v (by omega), eq_comm, add_eq_left, mul_eq_zero] at sum
    exact sum.resolve_left (pow_ne_zero _ period_ne)

private def xy (i j : ℕ) : List Bool :=
  List.replicate i false ++ true :: List.replicate j false

private theorem xy_succ (i j) : xy (i+1) j = false :: xy i j := by
  simp [xy, List.replicate_succ]

private theorem insert_letter (f : List Bool → ℂ) (i j : ℕ) :
    shuffleSum f [false] (xy i j) =
    (i+1:ℂ) * f (xy (i+1) j) + (j+1:ℂ) * f (xy i (j+1)) := by
  induction i generalizing f with
  | zero =>
    rw [xy_succ]
    change shuffleSum f (false :: []) (true :: List.replicate j false) = _
    rw [shuffleSum_cons_cons, shuffleSum_nil_left,
      ← List.replicate_one, shuffleSum_replicate, nsmul_eq_mul, Nat.add_comm 1 j,
      Nat.choose_one_right]
    simp [xy]
  | succ i ih =>
    rw [xy_succ, shuffleSum_cons_cons, shuffleSum_nil_left, ih,
      xy_succ (i+1), xy_succ i, xy_succ i]
    push_cast
    ring

private theorem binomial (i j : ℕ) :
    ((i+j+1).choose (j+1) : ℂ) * (j+1) = ((i+1+j).choose j : ℂ) * (i+1) := by
  have e := Nat.choose_mul_succ_eq (i+j) j
  rw [show i+j+1-j = i+1 by omega, Nat.mul_comm, Nat.add_one_mul_choose_eq] at e
  rw [show i+1+j = i+j+1 by omega]
  exact_mod_cast e

private theorem Primitive.value (h : Primitive n f) (hn : i+j+1 = n) :
    f (xy i j) = (-1:ℂ)^j * (i+j).choose j * f (word [n]) := by
  induction j generalizing i with
  | zero => simp [xy, ← hn, word_cons]
  | succ j ih =>
    have e := h.primitive [false] (xy i j) (by simp) (by simp [xy])
      (by simp [xy]; omega)
    rw [insert_letter, ih (by omega)] at e
    apply mul_right_cancel₀ (show (j:ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero j)
    rw [pow_succ, mul_right_comm _ (f (word [n])), mul_assoc _ _ ((j:ℂ)+1)]
    rw [show i+j.succ = i+j+1 by omega, binomial]
    linear_combination e


private theorem no_y {w : List Bool} (hd : w.count true = 0) :
    w = List.replicate w.length false := by
  rw [List.eq_replicate_length]
  rintro (_|_) hi
  · rfl
  · have := List.count_pos_iff.mpr hi; omega

private theorem only_y {w : List Bool} (hw : w.length = n) (hd : w.count true = 1) :
    ∃ i j, i+j+1 = n ∧ w = xy i j := by
  obtain ⟨p,t,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp
    (show 0 < w.count true by omega))
  simp only [List.count_append, List.count_cons_self] at hd
  simp only [List.length_append, List.length_cons] at hw
  refine ⟨p.length, t.length, by omega, ?_⟩
  exact congrArg₂ (fun u v => u ++ true :: v)
    (no_y (w := p) (by omega)) (no_y (w := t) (by omega))

theorem singleton_weight (hn : 0 < n) : (word [n]).length = n := by
  simp [word_cons]; omega

theorem Primitive.pure (h : Primitive n f) (hn : 0 < n) (h1 : n = 1 → f [false] = 0) :
    f (List.replicate n false) = 0 := by
  by_cases e : n = 1
  · simpa [e] using h1 e
  have t := h.primitive (List.replicate (n-1) false) (List.replicate 1 false)
    (by simp; omega) (by simp) (by simp; omega)
  rw [shuffleSum_replicate, nsmul_eq_mul, Nat.choose_succ_self_right, Nat.sub_add_cancel hn] at t
  exact (mul_eq_zero.mp t).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem Primitive.layer (h : Primitive n f) (hn : 0 < n) (h1 : n = 1 → f [false] = 0)
    (hm : Multiple a (f (word [n]))) :
    Layer n 1 a f where
  ord := h.ord
  shallow w hw hd := by
    rw [no_y (by omega : w.count true = 0), hw, h.pure hn h1]
  integral w hw hd := by
    obtain ⟨i,j,e,rfl⟩ := only_y hw hd
    obtain ⟨k, hk⟩ := hm
    refine ⟨(-1:ℤ_[2])^j * (i+j).choose j * k, ?_⟩
    rw [h.value e, hk]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring

theorem Primitive.pivot (h : Primitive n f) (hn : 0 < n) (h1 : n = 1 → f [false] = 0)
    (hm : Multiple (2*a) (f (word [n]) - a)) : Pivot (word [n]) a f where
  layer := by
    rw [singleton_weight hn, word_depth, List.length_singleton]
    exact h.layer hn h1 hm.shift
  odd := hm
  before w hw hd lt := by
    rw [singleton_weight hn] at hw
    rw [word_depth, List.length_singleton] at hd
    obtain ⟨i,j,e,rfl⟩ := only_y hw hd
    exfalso
    rw [xy, word_cons, word_nil, show n-1 = i+j by omega, List.replicate_add,
      List.append_assoc, lt_after_prefix] at lt
    cases j with
    | zero => simp at lt
    | succ j =>
      rw [List.replicate_succ, List.cons_append, List.cons_lt_cons_iff] at lt
      simp at lt
      exact (by decide : ¬ true < false) lt

end TruthMines.Results.DeligneEulerSums
