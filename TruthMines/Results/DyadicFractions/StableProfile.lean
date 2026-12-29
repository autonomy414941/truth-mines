module

public import TruthMines.Results.DyadicFractions.Collapse
public import TruthMines.Results.GeometricFractions.Syndetic

/-!
# Removing transient distinctions in a limiting profile

Only finitely many rows are at issue for any given relation. A single
fixed shift of the limiting profile makes every distinction in the
remaining profile recur infinitely often.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.GeometricFractions TruthMines.SparseFractions

variable {a : ℤ} {I K : Type} [Field K] {u : ℕ → ℕ} {d : I → ℕ → ℤ}

private theorem settle (P : ℕ → Prop) : ∀ᶠ n in atTop, P n → ∃ᶠ m in atTop, P m := by
  by_cases h : ∃ᶠ m in atTop, P m
  · exact Eventually.of_forall fun _ _ => h
  exact (not_frequently.mp h).mono fun _ hn hp => False.elim (hn hp)

private theorem crop (P : ℕ → Prop) {N : ℕ}
    (h : ∀ n ≥ N, P n → ∃ᶠ m in atTop, P m) (he : ∃ j, P (N+j)) :
    ∃ᶠ j in atTop, P (N+j) := by
  obtain ⟨j,hj⟩ := he
  rw [frequently_atTop]
  intro i
  obtain ⟨m,hm,hp⟩ := frequently_atTop.mp (h (N+j) (Nat.le_add_right ..) hj) (N+i)
  exact ⟨m-N,by omega,by rwa [Nat.add_sub_of_le (by omega)]⟩

private def shift (s : LimitProfile u a d) (N : ℕ) : LimitProfile u a d where
  p n := s.p n + N
  tends := (tendsto_add_atTop_nat N).comp s.tends
  q j := s.q (N+j)
  grow j := s.grow _
  ratio j := by simpa only [add_assoc] using s.ratio (N+j)
  digit j i := s.digit (N+j) i
  occurs j i := by simpa only [add_assoc] using s.occurs (N+j) i
  floor j i := s.floor _ _

theorem stable_exists [Fintype I] (r : Root a K) (hu : Geometric u)
    (hd : ∀ i, Sparse u a (d i)) (hl : ∀ n i, a ≤ d i (u n)) :
    ∃ s : LimitProfile u a d, StableRows r.σ (s.pattern r).t := by
  obtain ⟨s⟩ := hu.limit hd hl
  let row := (s.pattern r).t
  have ha := eventually_all.mpr (fun i => settle (fun n => row n i ≠ 0))
  have hs := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    settle (fun n => row n i ≠ row n j)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.and hs)
  let t := shift s N
  refine ⟨t,t.nonneg r,t.finite r hd,?_,?_⟩
  · intro i hi
    exact crop (fun n => row n i ≠ 0) (N := N) (fun n hn => (hN n hn).1 i)
      (Function.ne_iff.mp hi)
  · intro i j hij
    exact crop (fun n => row n i ≠ row n j) (N := N) (fun n hn => (hN n hn).2 i j)
      (Function.ne_iff.mp hij)

end TruthMines.DyadicFractions
