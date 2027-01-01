module

public import TruthMines.Results.IndependentBases.PrimeTransfer
public import TruthMines.Results.IndependentBases.FiniteExponent

/-!
# Limit words read backwards from moving cuts

A limit of reversed prefixes inherits every bound on block counts.
For ordinary base expansions the finite sums of this limit are the
last few digits of the integer prefix before the cut.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable [Sampling] {d e : ℕ → ℤ} {i : ℕ → ℕ} {a : ℕ} {x : ℝ}

def reversed (d : ℕ → ℤ) (i : ℕ → ℕ) (e : ℕ → ℤ) : Prop :=
  Tendsto i along atTop ∧ ∀ k, ∀ᶠ n in along, e k = d (i n - (k+1))

theorem reverse_exists (hd : (Set.range d).Finite) (hi : Tendsto i along atTop) :
    ∃ e, reversed d i e := by
  let : Finite (Set.range d) := hd
  have h (k : ℕ) : ∃ z : Set.range d, ∀ᶠ n in along, z.val = d (i n - (k+1)) :=
    Ultrafilter.eventually_exists_iff.mp
      (.of_forall fun _ => ⟨⟨_,Set.mem_range_self _⟩,rfl⟩)
  choose z hz using h
  exact ⟨fun k => (z k).val,hi,hz⟩

theorem reversed.finite (h : reversed d i e) (hd : (Set.range d).Finite) :
    (Set.range e).Finite := by
  apply hd.subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨n,hn⟩ := (h.2 k).exists
  exact ⟨_,hn.symm⟩

theorem reversed.count (h : reversed d i e) (hd : (Set.range d).Finite) (m : ℕ) :
    words e m ≤ words d m := by
  let f : (Fin m → ℤ) → Fin m → ℤ := fun y => y ∘ Fin.rev
  refine le_trans ?_ (Set.ncard_image_le (f := f) (finite_blocks hd m))
  apply Set.ncard_le_ncard _ ((finite_blocks hd m).image f)
  rintro _ ⟨k,rfl⟩
  have hall : ∀ᶠ n in along, ∀ r : Fin m, e (k+r.val) = d (i n - (k+r.val+1)) :=
    eventually_all.mpr fun r => h.2 _
  obtain ⟨n,hn,he⟩ := ((h.1.eventually (eventually_ge_atTop (k+m))).and hall).exists
  refine ⟨_,Set.mem_range_self (i n - (k+m)),?_⟩
  funext r
  simp only [f, Function.comp_apply, block, Fin.val_rev, he r]
  congr 1
  omega

theorem reversed.series_eq (h : reversed (digit a x) i e) (m : ℕ) :
    ∀ᶠ n in along, series a e m = (code a x m (i n - m) : ℚ) := by
  induction m with
  | zero => simp [series,chunk,code]
  | succ m ih =>
    filter_upwards [ih,h.2 m,h.1.eventually (eventually_ge_atTop (m+1))] with n hn hm hi
    have hs : series a e (m+1) = series a e m + (a : ℚ)^m * (e m : ℚ) := by
      simp [series,chunk,Finset.sum_range_succ]
    rw [hs,hn,hm,digit,code,code,code,Nat.sub_add_cancel (by omega : m ≤ i n),
      Nat.sub_add_cancel hi,show i n - m = i n - (m+1) + 1 by omega]
    push_cast
    ring

end TruthMines.IndependentBases
