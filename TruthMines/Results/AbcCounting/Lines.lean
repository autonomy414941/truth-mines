module

public import TruthMines.Results.AbcCounting.Lattice
public import Mathlib.Data.Int.Interval

/-!
# Removing the three degenerate lines

On a line with a vanishing entry, the absolute value of each other
entry is divisible by the product of its two moduli. These contributions
are negligible when the volume is small compared to X² and each modulus
is small compared to X. Neither condition requires balanced moduli.
-/

open Real Finset TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting.Moduli

private lemma multiples_count {α : Type} (s : Finset α) (f : α → ℤ)
    (hi : Set.InjOn f s) {d : ℕ} (hd : 0 < d) {X : ℝ} (hX : 0 ≤ X)
    (hs : ∀ i ∈ s, d ∣ (f i).natAbs ∧ ((f i).natAbs : ℝ) ≤ X) :
    (#s : ℝ) * d ≤ d + 2 * X := by
  let N := ⌊X / d⌋₊
  let k := fun i => f i / (d : ℤ)
  have he (i) (h : i ∈ s) : k i * (d : ℤ) = f i :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hs _ h).1)
  have hi' : Set.InjOn k s := fun i h j h' hh =>
    hi h h' ((he i h).symm.trans ((congrArg (· * (d : ℤ)) hh).trans (he j h')))
  have hm : Set.MapsTo k s (Icc (-(N : ℤ)) N) := by
    intro i h
    have hu : (k i).natAbs ≤ N := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity), ← Nat.cast_mul, ← Int.natAbs_natCast d,
        ← Int.natAbs_mul, he i h]
      exact (hs i h).2
    exact mem_Icc.mpr (by omega)
  have hc := card_le_card_of_injOn k hm hi'
  rw [Int.card_Icc] at hc
  have hn : #s ≤ 2 * N + 1 := by omega
  have hx : (N : ℝ) * d ≤ X :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  apply (mul_le_mul_of_nonneg_right (show (#s : ℝ) ≤ 2 * N + 1 by exact_mod_cast hn)
    (Nat.cast_nonneg d)).trans
  linarith

variable {M : Moduli} {X : ℝ}

private lemma line {s : Finset Signed} {d m : ℕ} (hd : 0 < d)
    (he : M.volume = d * m) (f : Signed → ℤ) (hi : Set.InjOn f s)
    (hX : 0 ≤ X) (h : ∀ u ∈ s, d ∣ (f u).natAbs ∧ ((f u).natAbs : ℝ) ≤ X) :
    (#s : ℝ) * M.volume ≤ M.volume + 2 * X * m := by
  rw [he, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right (multiples_count s f hi hd hX h)
    (Nat.cast_nonneg (α := ℝ) m)]

private lemma degenerate (s : Finset Signed) (hs : ∀ u ∈ s, M.LatticePoint X u)
    (hX : 0 ≤ X) :
    (#(s.filter fun u => u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0) : ℝ) * M.volume ≤
      3 * M.volume + 2 * X * ((M.a : ℝ) + M.b + M.c) := by
  let S := s.filter (fun u => u.1 = 0)
  let T := s.filter (fun u => u.2.1 = 0)
  let U := s.filter (fun u => u.2.2 = 0)
  have ha : (#S : ℝ) * M.volume ≤ M.volume + 2 * X * M.a := by
    apply line (Nat.mul_pos M.hb M.hc) (by unfold volume; ring) (fun u => u.2.1) _ hX
    · intro u hu
      obtain ⟨hi,he⟩ := mem_filter.mp hu
      obtain ⟨h,hp,_,hb,hc⟩ := hs u hi
      have hh : u.2.2.natAbs = u.2.1.natAbs := by omega
      rw [hh] at hc
      exact ⟨M.bc.mul_dvd_of_dvd_of_dvd hb hc, (peak_le.mp hp).2.1⟩
    · intro u hu v hv he
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      have h := (hs u hu).1
      have h' := (hs v hv).1
      exact Prod.ext (hu'.trans hv'.symm) (Prod.ext he (by linarith only [h,h',he,hu',hv']))
  have hb : (#T : ℝ) * M.volume ≤ M.volume + 2 * X * M.b := by
    apply line (Nat.mul_pos M.ha M.hc) (by unfold volume; ring) (fun u => u.1) _ hX
    · intro u hu
      obtain ⟨hi,he⟩ := mem_filter.mp hu
      obtain ⟨h,hp,ha,_,hc⟩ := hs u hi
      have hh : u.2.2.natAbs = u.1.natAbs := by omega
      rw [hh] at hc
      exact ⟨M.ac.mul_dvd_of_dvd_of_dvd ha hc, (peak_le.mp hp).1⟩
    · intro u hu v hv he
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      have h := (hs u hu).1
      have h' := (hs v hv).1
      exact Prod.ext he (Prod.ext (hu'.trans hv'.symm) (by linarith only [h,h',he,hu',hv']))
  have hc : (#U : ℝ) * M.volume ≤ M.volume + 2 * X * M.c := by
    apply line (Nat.mul_pos M.ha M.hb) rfl (fun u => u.1) _ hX
    · intro u hu
      obtain ⟨hi,he⟩ := mem_filter.mp hu
      obtain ⟨h,hp,ha,hb,_⟩ := hs u hi
      have hh : u.2.1.natAbs = u.1.natAbs := by omega
      rw [hh] at hb
      exact ⟨M.ab.mul_dvd_of_dvd_of_dvd ha hb, (peak_le.mp hp).1⟩
    · intro u hu v hv he
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      have h := (hs u hu).1
      have h' := (hs v hv).1
      exact Prod.ext he (Prod.ext (by linarith only [h,h',he,hu',hv']) (hu'.trans hv'.symm))
  rw [filter_or, filter_or]
  have hs' : (#(S ∪ (T ∪ U)) : ℝ) ≤ #S + ((#T : ℝ) + #U) := by
    exact_mod_cast (card_union_le S (T ∪ U)).trans (Nat.add_le_add_left (card_union_le T U) _)
  apply (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)).trans
  linarith only [ha,hb,hc]

theorem many (M : Moduli) {X : ℝ} (hX : 0 ≤ X)
    (hv : 48 * (M.volume : ℝ) ≤ X^2)
    (hm : 32 * ((M.a : ℝ) + M.b + M.c) ≤ X) :
    ∃ t : Finset Signed, (∀ u ∈ t, M.Member X u) ∧ X^2 ≤ 8 * #t * (M.volume : ℝ) := by
  obtain ⟨s,hs,h⟩ := M.lattice_lower hX
  let P := fun u : Signed => u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2 = 0
  refine ⟨s.filter fun u => ¬P u, ?_, ?_⟩
  · intro u hu
    obtain ⟨hi,he⟩ := mem_filter.mp hu
    simp only [P, not_or] at he
    exact ⟨⟨(hs u hi).1, he⟩,(hs u hi).2⟩
  have he := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := s) P)
  rw [Nat.cast_add] at he
  have hd := degenerate s hs hX
  unfold P at he ⊢
  linarith only [mul_le_mul_of_nonneg_right hm hX, hv, h, hd,
    congrArg (· * (M.volume : ℝ)) he]

end TruthMines.Results.AbcCounting.Moduli
