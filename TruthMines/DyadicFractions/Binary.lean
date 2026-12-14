module

public import TruthMines.DyadicFractions.Freedom
public import TruthMines.GeometricFractions.PrefixGrowth
public import TruthMines.SparseFractions.Freedom
public import TruthMines.SparseFractions.Necessity

/-!
# Prefix systems on a doubling grid

Every binary column acts by one digit change on a subset of the
indices. The quadratic scale at the start of the next gap is the
square of the current scale.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.GeometricFractions TruthMines.SparseFractions TruthMines.ContinuedFractions

structure Doubling (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  double : ∀ n, gap u (n+1) = gap u n * 2

variable {a b : ℤ} {I J K : Type} [Field K] {u : ℕ → ℕ} {d : I → ℕ → ℤ}

theorem Doubling.geometric (hu : Doubling u) : Geometric u :=
  ⟨hu.strict,2,fun n => ⟨2,le_rfl,le_rfl,hu.double n⟩⟩

/-- Each column may be any subset of the index set, including the empty set. -/
def Binary (u : ℕ → ℕ) (a b : ℤ) (d : I → ℕ → ℤ) :=
  ∀ n i, d i (u n) = a ∨ d i (u n) = b

theorem Binary.floor (h : Binary u a b d) (hab : a < b) (n : ℕ) (i : I) :
    a ≤ d i (u n) := by
  rcases h n i with he|he <;> omega

def mask (u : ℕ → ℕ) (a : ℤ) (d : I → ℕ → ℤ) (n : ℕ) (i : I) :=
  d i (u (n+1)) ≠ a

theorem masks (hu : Doubling u) (hd : ∀ i, Sparse u a (d i)) (hb : Binary u a b d)
    (ht : DistinctTails a d) :
    (∀ i, ∃ᶠ n in atTop, mask u a d n i) ∧
    (∀ i j, i ≠ j → ∃ᶠ n in atTop, mask u a d n i ≠ mask u a d n j) := by
  constructor
  · exact fun i => often_of_strict hu.strict (ht.1 i) (fun k hk h => h ((hd i).outside k hk))
  intro i j hij
  have he := often_of_strict hu.strict (ht.2 i j hij) (fun k hk h =>
    h (((hd i).outside k hk).trans ((hd j).outside k hk).symm))
  refine he.mono fun n hn e => ?_
  have hi := hb (n+1) i
  have hj := hb (n+1) j
  unfold mask at e
  have := iff_of_eq e
  omega

variable {r : Root a K} [Fintype J] [CharZero K]

private theorem ordinary (r : Root a K) (hab : a < b) (he : 2*(b-a)^2 ≠ a^2+4) :
    Ordinary (r.change b) := by
  have hn := mul_ne_zero (neg_ne_zero.mpr (two_ne_zero (α := K)))
    (mt r.change_zero.mp hab.ne')
  refine ⟨mul_ne_zero hn (fun h => r.change_ne_neg_one _ (eq_neg_of_add_eq_zero_right h)),
    mul_ne_zero hn (sub_ne_zero.mpr (r.change_ne_one _).symm),?_⟩
  intro h
  have hh : (2 : K) * ((b : K)-a)^2 = (a : K)^2+4 := by
    rw [← r.gap_sq]
    rw [Root.change,div_pow,← mul_div_assoc] at h
    exact (div_eq_one_iff_eq (pow_ne_zero 2 r.gap_ne)).mp (sub_eq_zero.mp h).symm
  apply he
  exact_mod_cast hh

theorem evolution (r : Root a K) (hu : Doubling u)
    (hd : ∀ i, Sparse u a (d i)) (hb : Binary u a b d)
    (hab : a < b) (he : 2*(b-a)^2 ≠ a^2+4) (p : J → I) :
    Evolution (r.change b) (fun n => r.ratio ^ gap u n) (r.records u d p)
      (fun n => mask u a d n ∘ p) := by
  refine ⟨ordinary r hab he,fun n => by rw [hu.double,pow_mul],?_⟩
  intro n
  have hs (j : J) : shock (r.change (d (p j) (u (n+1)))) =
      if mask u a d n (p j) then shock (r.change b) else 1 := by
    rcases hb (n+1) (p j) with h|h
    · simp [mask,h,r.change_zero.mpr (rfl : a = a),shock_zero]
    · simp [mask,h,hab.ne']
  refine ⟨(r.leading ^ gap u n) ^ Fintype.card J,
    pow_ne_zero _ (pow_ne_zero _ r.leading_ne),?_⟩
  simp only [Root.records,r.advance_of_strict hu.strict (hd _),hs,pack_scale,
    pack_mul,block,act,Function.comp_apply,gap,mul_assoc]

theorem short_records (hr : Generated r) (hu : Spaced u) (hd : ∀ i, Sparse u a (d i))
    (p : J → I) :
    ∃ B, Shortens (fun n => r.ratio ^ gap u n) (entries ∘ r.records u d p) B := by
  have hb (v : Coord J) : Moderate r (denominatorSize r u id)
      (fun n => entries (r.records u d p n) v) := by
    simp only [entries,Root.records,pack_apply]
    exact Moderate.prod hr _ fun j => moderate_state r hr hu (hd (p j)) id _ _
  obtain ⟨B,hB⟩ := Moderate.uniform (denominatorSize_one r u id) (F := entries ∘ r.records u d p) hb
  exact ⟨_,shorten hr (UnitScale.powers r (gap u)) (small_ratio r hu tendsto_id) hB⟩

end TruthMines.DyadicFractions
