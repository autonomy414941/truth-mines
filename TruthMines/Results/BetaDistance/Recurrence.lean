module

public import TruthMines.Results.BetaDistance.Signal

/-!
# Recovering a fixed difference from any nonzero integer filter

Two raw strings with equal outputs have a difference satisfying a
homogeneous recurrence. Its states range over a finite set. Along a
sufficiently long common output a state repeats, and the factorial
of the number of states is a common multiple of every possible
period. This argument also applies if Q vanishes at the base.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {S : Finset ℕ} {q z d : ℕ → ℤ} {m M N : ℕ}

/-- A recurrence determines the continuation from the first m terms,
where m is the largest index with nonzero coefficient. -/
private theorem determined (hm : m ∈ S) (hq : q m ≠ 0)
    (ht : ∀ k ∈ S, q k ≠ 0 → k ≤ m)
    {u v : ℕ → ℤ} (hu : ∑ k ∈ S, q k * u k = 0) (hv : ∑ k ∈ S, q k * v k = 0)
    (he : ∀ k < m, u k = v k) : u m = v m := by
  have h : ∑ k ∈ S, q k * (u k - v k) = q m * (u m - v m) := by
    refine sum_eq_single m (fun k hk hne => ?_) (fun h => (h hm).elim)
    by_cases h : q k = 0
    · rw [h,zero_mul]
    rw [he k (lt_of_le_of_ne (ht k hk h) hne),sub_self,mul_zero]
  rw [← sub_eq_zero,← mul_eq_zero_iff_left hq,← h]
  simp only [mul_sub,sum_sub_distrib,hu,hv,sub_self]

private theorem propagate (hm : m ∈ S) (hq : q m ≠ 0)
    (ht : ∀ k ∈ S, q k ≠ 0 → k ≤ m)
    (hz : ∀ r < N, ∑ k ∈ S, q k * z (r+k) = 0)
    {a b : ℕ} (hab : a < b) (he : block z m a = block z m b) :
    ∀ l, b+l < N → z (a+l) = z (b+l) := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl
    by_cases h : l < m
    · exact congrFun he ⟨l,h⟩
    let r := l-m
    have hr : r + m = l := Nat.sub_add_cancel (by omega)
    have hh := determined hm hq ht (u := fun k => z (a+r+k)) (v := fun k => z (b+r+k))
      (hz _ (by omega)) (hz _ (by omega)) (fun k hk => by
        rw [Nat.add_assoc,Nat.add_assoc]
        exact ih (r+k) (by omega) (by omega))
    rwa [Nat.add_assoc,Nat.add_assoc b,hr] at hh

private theorem synchronize (hm : m ∈ S) (hq : q m ≠ 0)
    (ht : ∀ k ∈ S, q k ≠ 0 → k ≤ m)
    (hz : ∀ r < M+M.factorial+1, ∑ k ∈ S, q k * z (r+k) = 0)
    {a b : ℕ} (hab : a < b) (hb : b ≤ M) (he : block z m a = block z m b) :
    z M = z (M+M.factorial) := by
  have h := propagate hm hq ht hz hab he
  have hstep (i : ℕ) (hi : M ≤ i) (hi' : i+(b-a) ≤ M+M.factorial) :
      z i = z (i+(b-a)) := by
    simpa only [show a+(i-a)=i by omega,show b+(i-a)=i+(b-a) by omega] using
      h (i-a) (by omega)
  have hall (j : ℕ) (hj : (b-a)*j ≤ M.factorial) : z M = z (M+(b-a)*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ] at hj ⊢
      rw [← Nat.add_assoc]
      exact (ih (by omega)).trans (hstep _ (by omega) (by omega))
  obtain ⟨j,hj⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) (by omega : b-a ≤ M)
  exact (hall j hj.ge).trans (by rw [hj])

private theorem repetition {A : Type} [Fintype A] (x : ℕ → A) :
    ∃ a b, a < b ∧ b ≤ Fintype.card A ∧ x a = x b := by
  let f (i : Fin (Fintype.card A + 1)) := x i.val
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; omega)
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hab (Fin.ext h)) with h | h
  · exact ⟨a,b,h,by omega,he⟩
  · exact ⟨b,a,h,by omega,he.symm⟩

theorem recover (hd : (Set.range d).Finite) (hq : ∃ k ∈ S, q k ≠ 0) :
    ∃ (M P W : ℕ) (f : (Fin W → ℤ) → ℤ), 0 < P ∧ ∀ i,
      f (block (signal S q d) W i) = d (i+M) - d (i+(M+P)) := by
  let T := S.filter fun k => q k ≠ 0
  have hT : T.Nonempty := by
    obtain ⟨k,hk,h⟩ := hq
    exact ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
  let m := T.max' hT
  obtain ⟨hm,hqm⟩ := mem_filter.mp (T.max'_mem hT)
  have ht (k) (hk : k ∈ S) (h : q k ≠ 0) : k ≤ m := T.le_max' k (mem_filter.mpr ⟨hk,h⟩)
  let A := Set.range (block d m)
  let : Fintype A := (finite_blocks hd m).fintype
  let M := Fintype.card (A × A)
  let W := M+M.factorial+1
  let g := block (signal S q d) W
  let y (i : ℕ) := d (i+M) - d (i+(M+M.factorial))
  have det (i j : ℕ) (h : g i = g j) : y i = y j := by
    let z (r : ℕ) := d (i+r) - d (j+r)
    have hz (r : ℕ) (hr : r < W) : ∑ k ∈ S, q k * z (r+k) = 0 := by
      have hh : signal S q d (i+r) = signal S q d (j+r) := congrFun h ⟨r,hr⟩
      simp only [z,mul_sub,sum_sub_distrib,← Nat.add_assoc]
      exact sub_eq_zero.mpr hh
    let x (r : ℕ) : A × A := (⟨_,Set.mem_range_self (i+r)⟩,⟨_,Set.mem_range_self (j+r)⟩)
    obtain ⟨a,b,hab,hb,he⟩ := repetition x
    have h₁ : block d m (i+a) = block d m (i+b) :=
      congrArg (fun u : A × A => u.1.val) he
    have h₂ : block d m (j+a) = block d m (j+b) :=
      congrArg (fun u : A × A => u.2.val) he
    have he' : block z m a = block z m b := by
      funext k
      simp only [block,z,← Nat.add_assoc]
      exact congrArg₂ (· - ·) (congrFun h₁ k) (congrFun h₂ k)
    have hs := synchronize hm hqm ht (M := M) hz hab hb he'
    unfold z at hs
    unfold y
    omega
  let f (b : Fin W → ℤ) := if h : ∃ i, g i = b then y h.choose else 0
  refine ⟨M,M.factorial,W,f,Nat.factorial_pos _,fun i => ?_⟩
  have h : ∃ j, g j = g i := ⟨i,rfl⟩
  exact (dite_eq_left h).trans (det _ _ h.choose_spec)

end TruthMines.BetaDistance
