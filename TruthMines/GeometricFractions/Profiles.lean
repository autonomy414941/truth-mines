module

public import TruthMines.GeometricFractions.Spacing
public import TruthMines.GeometricFractions.Window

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

open TruthMines.ContinuedFractions

variable {a : ℤ} {I K J : Type} [Field K] {u : ℕ → ℕ} {d : I → ℕ → ℤ}

/-- The letter at offset j is read at the end of gap p(n)+j. -/
structure Profile (u : ℕ → ℕ) (a : ℤ) (d : I → ℕ → ℤ) where
  p : ℕ → ℕ
  tends : Tendsto p atTop atTop
  q : ℕ → ℕ
  grow : ∀ j, 2 ≤ q j
  ratio : ∀ j, ∀ᶠ n in atTop, gap u (p n+j+1) = gap u (p n+j) * q j
  digit : ℕ → I → ℤ
  occurs : ∀ j i, ∀ᶠ n in atTop, d i (u (p n+j+1)) = digit j i
  floor : ∀ j i, a ≤ digit j i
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

variable (r : Root a K)

def pattern : Pattern I K where
  q := s.q
  grow := s.grow
  t j i := r.change (s.digit j i)
  unit j i := by
    intro he
    exact r.change_ne_neg_one _ (eq_neg_of_add_eq_zero_right he)

theorem distinct (hd : ∀ i, Sparse u a (d i)) : Distinct r.σ (s.pattern r).t := by
  constructor
  · intro j i
    change 0 ≤ r.σ (r.change (s.digit j i))
    rw [Root.change,map_div₀,map_sub,map_intCast,map_intCast]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast s.floor j i)) r.gap_pos.le
  · intro i
    obtain ⟨_,hb⟩ := (hd i).bounded
    refine (hb.finite.image (fun z => r.σ (r.change z))).subset ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨n,hn⟩ := (s.occurs j i).exists
    exact ⟨s.digit j i,⟨_,hn⟩,rfl⟩
  · exact fun i => (s.active i).mono fun _ h => mt r.change_zero.mp h
  · exact fun i k h => (s.separate i k h).mono fun _ he => mt r.change_inj.mp he

end Profile

end TruthMines.GeometricFractions
