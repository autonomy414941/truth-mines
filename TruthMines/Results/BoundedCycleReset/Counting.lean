module

public import TruthMines.Results.BoundedCycleReset.Extension
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting only the bounded profiles

The second weight vector may concentrate on coordinates with
exceptionally small stationary probability. The resulting return
time is short enough to allow one excursion per bounded profile.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.BoundedCycleReset

variable {ι : Type*} [Fintype ι] {hit : ℕ → (ι → ℕ) → Prop} {d : (ι → ℕ) → ι → ℚ}
    {P : ι → ι → ℚ} {p w : ι → ℚ} {B Z n T D E L A J U K : ℕ}

private lemma finite_climb (f : (ι → ℕ) → ℚ) (m : ℕ)
    (ht : (D+1)^Fintype.card ι * m ≤ T)
    (hs : ∃ x, hit 0 x ∧ 0 < f x ∧ ∀ i, x i ≤ D)
    (step : ∀ t x, t+m ≤ T → hit t x → 0 < f x →
      ∃ y, hit (t+m) y ∧ (∀ i, y i ≤ D) ∧ f x < f y) : False := by
  classical
  let box := @Finset.univ (ι → Fin (D+1)) _
  let below := fun x => box.filter (fun y => f (fun i => (y i).val) < f x)
  have he (x) (hx : ∀ i, x i ≤ D) (y) (hy : f x < f y) : #(below x) < #(below y) := by
    refine card_lt_card ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hb,hl⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hb,hl.trans hy⟩
    intro h
    let z := fun i => (⟨x i, Nat.lt_succ_iff.mpr (hx i)⟩ : Fin (D+1))
    have hz : z ∈ below y := mem_filter.mpr ⟨mem_univ _,hy⟩
    exact lt_irrefl _ (mem_filter.mp (h hz)).2
  have grow (q : ℕ) (hq : q*m ≤ T) :
      ∃ x, hit (q*m) x ∧ 0 < f x ∧ (∀ i, x i ≤ D) ∧ q ≤ #(below x) := by
    induction q with
    | zero =>
      obtain ⟨x,hx,hf,hb⟩ := hs
      exact ⟨x,by simpa using hx,hf,hb,Nat.zero_le _⟩
    | succ q ih =>
      rw [Nat.succ_mul] at hq ⊢
      obtain ⟨x,hx,hf,hb,hl⟩ := ih (by omega)
      obtain ⟨y,hy,hy',hxy⟩ := step _ _ hq hx hf
      exact ⟨y,hy,hf.trans hxy,hy',Nat.succ_le_of_lt (hl.trans_lt (he x hb y hxy))⟩
  obtain ⟨x,_,_,hb,hq⟩ := grow _ ht
  have hlt : #(below x) < #box := by
    refine card_lt_card ⟨filter_subset _ _,?_⟩
    intro h
    let z := fun i => (⟨x i, Nat.lt_succ_iff.mpr (hb i)⟩ : Fin (D+1))
    exact lt_irrefl _ (mem_filter.mp (h (mem_univ z))).2
  simp only [box,card_univ,Fintype.card_fun,Fintype.card_fin] at hlt
  exact hlt.not_ge hq

/-- Sufficient inequalities for passing from a ceiling on one coordinate
to a contradiction. -/
structure Budget (p : ι → ℚ) (B Z n K T U A J D E L : ℕ) : Prop where
  time : 0 < T
  horizon : T ≤ B
  cap : 2*B*K ≤ T*U
  large : ∃ i, 1 ≤ (A:ℚ) * p i
  gap : ∀ i, (A:ℚ) * p i < 1 → (J:ℚ) * p i ≤ 1
  box : 4 * Fintype.card ι * (A * U) ≤ D
  dpos : 1 ≤ D
  epos : 0 < E
  jump : 2*A*B ≤ E * J
  log : Z*n^2*Fintype.card ι*E < 2^L
  steps : (D+1)^Fintype.card ι * (2*E*L+1) ≤ T

/-- In twice the given time, any specified coordinate can exceed K. -/
theorem Process.grow (H : Process hit d P p B Z n) (j : ι)
    (b : Budget p B Z n K T U A J D E L) (hk : K < n) :
    ∃ x, hit (T+T) x ∧ (K:ℚ) < d x j := by
  by_contra! h
  have hu (x) (hx : hit T x) : test p (d x) ≤ U := by
    have ht : (0:ℚ) < T := by exact_mod_cast b.time
    apply le_of_mul_le_mul_left _ ht
    exact (H.capped j hx b.horizon h).trans (by exact_mod_cast b.cap)
  obtain ⟨w,W⟩ := H.returning b.large b.gap b.box b.epos b.jump hu
  obtain ⟨x,hx,hf,hb⟩ := H.start
  apply finite_climb (hit := hit) (fun y => test p (d y)) _ b.steps
    ⟨x,hx,hf,fun i => (hb i).trans b.dpos⟩
  intro t y ht hy hf'
  exact H.extend W b.log hy ht hf'
    ⟨j,(h y (H.mono (by omega) hy)).trans_lt (by exact_mod_cast hk)⟩

end TruthMines.Results.BoundedCycleReset
