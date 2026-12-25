module

public import TruthMines.Results.StrictStability.RootSets
public import TruthMines.Results.StrictStability.LocalSeries

/-!
The multiplicity pattern is the filter (6) of Yuxuan Du, with H = 105.
The odd orders keep the full spectrum invariant under squaring.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def plusSet : Multiset AC :=
  105 • positiveRoots 1 + 70 • negativeRoots 3 + 21 • negativeRoots 5 + 15 • negativeRoots 7

def minusSet : Multiset AC :=
  105 • negativeRoots 1 + 70 • positiveRoots 3 + 21 • positiveRoots 5 + 15 • positiveRoots 7

abbrev Sample := ℤ × AC

def spectrum : Multiset Sample :=
  4 • (plusSet.map (Prod.mk 1)) + 5 • (minusSet.map (Prod.mk 2)) +
    2 • (plusSet.map (Prod.mk 3))

set_option maxRecDepth 8192 in
theorem spectrum_mem {e : Sample} (h : e ∈ spectrum) :
    admissible e.1 ∧ ‖inc e.2‖ = 1 := by
  have hp (x : AC) (hx : x ∈ plusSet) : ‖inc x‖ = 1 := by
    norm_num only [plusSet,Multiset.mem_add,Multiset.mem_nsmul,Ne,not_false_eq_true,
      true_and,OfNat.ofNat_ne_zero] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · exact positive_unit (by decide : 0 < 1) x hx
    · exact negative_unit (by decide : 0 < 3) x hx
    · exact negative_unit (by decide : 0 < 5) x hx
    · exact negative_unit (by decide : 0 < 7) x hx
  have hn (x : AC) (hx : x ∈ minusSet) : ‖inc x‖ = 1 := by
    norm_num only [minusSet,Multiset.mem_add,Multiset.mem_nsmul,Ne,not_false_eq_true,
      true_and,OfNat.ofNat_ne_zero] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · exact negative_unit (by decide : 0 < 1) x hx
    · exact positive_unit (by decide : 0 < 3) x hx
    · exact positive_unit (by decide : 0 < 5) x hx
    · exact positive_unit (by decide : 0 < 7) x hx
  simp only [spectrum,Multiset.mem_add,Multiset.mem_nsmul,Multiset.mem_map] at h
  rcases h with (⟨_,x,hx,rfl⟩|⟨_,x,hx,rfl⟩)|⟨_,x,hx,rfl⟩
  all_goals dsimp only
  · exact ⟨Or.inl rfl,hp x (by assumption)⟩
  · exact ⟨Or.inr (Or.inl rfl),hn x (by assumption)⟩
  · exact ⟨Or.inr (Or.inr rfl),hp x (by assumption)⟩

def replaceRoot (f : AC → AC) (e : Sample) : Sample := (e.1,f e.2)

theorem spectrum_stable {f : AC → AC} (h : Reindexes f)
    (hp : ∀ x n, x^(n:ℕ) = 1 → (f x)^n = 1) :
    spectrum.map (replaceRoot f) = spectrum := by
  have h₁ := stable_roots h hp (by decide : Odd 1)
  have h₃ := stable_roots h hp (by decide : Odd 3)
  have h₅ := stable_roots h hp (by decide : Odd 5)
  have h₇ := stable_roots h hp (by decide : Odd 7)
  have he : plusSet.map f = plusSet ∧ minusSet.map f = minusSet := by
    simp only [plusSet,minusSet,Multiset.map_add,Multiset.map_nsmul,
      h₁.1,h₁.2,h₃.1,h₃.2,h₅.1,h₅.2,h₇.1,h₇.2,and_self]
  have aux (s : Multiset AC) (K : ℤ) (hs : s.map f = s) :
      (s.map (Prod.mk K)).map (replaceRoot f) = s.map (Prod.mk K) := by
    simpa only [Multiset.map_map,Function.comp_def,replaceRoot] using congrArg (Multiset.map (Prod.mk K)) hs
  simp only [spectrum,Multiset.map_add,Multiset.map_nsmul,aux _ 1 he.1,aux _ 2 he.2,aux _ 3 he.1]

theorem spectrum_square : spectrum.map (replaceRoot (fun x => x^2)) = spectrum := by
  apply spectrum_stable Reindexes.square
  intro x n hx
  rw [pow_right_comm,hx,one_pow]

def mult (j : ℕ) : ℂ :=
  if j = 3 ∨ j = 6 then -1 else if j = 5 ∨ j = 7 then 0 else 1

theorem moments {j : ℕ} (hj : 0 < j) (hj' : j ≤ 8) :
    moment j plusSet = 105 * mult j ∧ moment j minusSet = -(105 * mult j) := by
  have hm (n : ℕ) (hn : 0 < n) :
      moment j (positiveRoots n) = if n ∣ j then (n:ℂ) else 0 := roots_moment hn j
  simp only [plusSet,minusSet,moment_add,moment_copies,
    hm 1 (by decide),hm 3 (by decide),hm 5 (by decide),hm 7 (by decide),
    negative_moment (by decide : 0 < 1) hj hj',negative_moment (by decide : 0 < 3) hj hj',
    negative_moment (by decide : 0 < 5) hj hj',negative_moment (by decide : 0 < 7) hj hj']
  interval_cases j <;> norm_num [mult]

end TruthMines.Results.StrictStability
