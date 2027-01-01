module

public import TruthMines.Results.GeometricFractions.Spacing
public import TruthMines.Results.GeometricFractions.Window

/-!
# A separating limit of grid patterns

Take a subsequence of starting indices p(n). At each fixed offset j,
the ratio of successive gaps and the letters at the next grid point
eventually agree with the specified data. In particular no common
period or substitution rule is required.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions

variable {a : ℤ} {I K J : Type} [Field K] {u : ℕ → ℕ} {d : I → ℕ → ℤ}

/-- The letter at offset j is read at the end of gap p(n)+j. -/
structure LimitProfile (u : ℕ → ℕ) (a : ℤ) (d : I → ℕ → ℤ) where
  p : ℕ → ℕ
  tends : Tendsto p atTop atTop
  q : ℕ → ℕ
  grow : ∀ j, 2 ≤ q j
  ratio : ∀ j, ∀ᶠ n in atTop, gap u (p n+j+1) = gap u (p n+j) * q j
  digit : ℕ → I → ℤ
  occurs : ∀ j i, ∀ᶠ n in atTop, d i (u (p n+j+1)) = digit j i
  floor : ∀ j i, a ≤ digit j i

/-- A limit which retains every distinction. -/
structure Profile (u : ℕ → ℕ) (a : ℤ) (d : I → ℕ → ℤ) extends LimitProfile u a d where
  active : ∀ i, ∃ᶠ j in atTop, digit j i ≠ a
  separate : ∀ i k, i ≠ k → ∃ᶠ j in atTop, digit j i ≠ digit j k

namespace Profile

variable (s : Profile u a d)

def restrict (f : J → I) (hf : Function.Injective f) : Profile u a (fun j => d (f j)) where
  p := s.p
  tends := s.tends
  q := s.q
  grow := s.grow
  ratio := s.ratio
  digit j i := s.digit j (f i)
  occurs j i := s.occurs j (f i)
  floor j i := s.floor j (f i)
  active i := s.active (f i)
  separate i k h := s.separate (f i) (f k) (hf.ne h)

end Profile

namespace LimitProfile

variable (s : LimitProfile u a d) (r : Root a K)

def pattern : Pattern I K where
  q := s.q
  grow := s.grow
  t j i := r.change (s.digit j i)
  unit j i := by
    intro he
    exact r.change_ne_neg_one _ (eq_neg_of_add_eq_zero_right he)

theorem nonneg (j : ℕ) (i : I) : 0 ≤ r.σ ((s.pattern r).t j i) := by
  change 0 ≤ r.σ (r.change (s.digit j i))
  rw [Root.change,map_div₀,map_sub,map_intCast,map_intCast]
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast s.floor j i)) r.gap_pos.le

theorem finite (hd : ∀ i, Sparse u a (d i)) (i : I) :
    (Set.range (fun j => r.σ ((s.pattern r).t j i))).Finite := by
  obtain ⟨_,hb⟩ := (hd i).bounded
  refine (hb.finite.image (fun z => r.σ (r.change z))).subset ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨n,hn⟩ := (s.occurs j i).exists
  exact ⟨s.digit j i,⟨_,hn⟩,rfl⟩

end LimitProfile

theorem Profile.distinct (s : Profile u a d) (r : Root a K)
    (hd : ∀ i, Sparse u a (d i)) : Distinct r.σ (s.pattern r).t := by
  refine ⟨s.nonneg r,s.finite r hd,?_,?_⟩
  · exact fun i => (s.active i).mono fun _ h => mt r.change_zero.mp h
  · exact fun i k h => (s.separate i k h).mono fun _ he => mt r.change_inj.mp he

end TruthMines.GeometricFractions
