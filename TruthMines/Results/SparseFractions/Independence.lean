module

public import TruthMines.Results.SparseFractions.Relation
public import TruthMines.Results.SparseFractions.Projective
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Algebraic independence of sparse continued fractions

Any rational polynomial relation persists on all sufficiently late
quadratic approximants. Homogenizing and using the independent terminal
parameters forces the polynomial to be zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

open MvPolynomial

variable {I : Type} {a : ℤ} {u : ℕ → ℕ} {d : I → ℕ → ℤ}

private theorem independent_finite [Fintype I] (ha : 1 ≤ a)
    (hu : Grid u) (hd : ∀ i, Sparse u a (d i))
    (hr : ∀ n i j, d i n + d j n = 2*a → d i n = d j n)
    (hb : ∀ i, ∃ᶠ n in atTop, d i n ≠ a)
    (hs : ∀ i j, i ≠ j → ∃ᶠ n in atTop, d i n ≠ d j n) :
    AlgebraicIndependent ℚ (fun i => value (d i)) := by
  rw [algebraicIndependent_iff]
  intro P hp
  obtain ⟨K,_,_,⟨r⟩⟩ := root_exists ha
  let Q := P.map (algebraMap ℚ K)
  let p : I × Fin Q.totalDegree → I := Prod.fst
  let G (n : ℕ) (i : I) := r.state (d i) (u n+1)
  have hf : ∀ᶠ n in atTop, form Q (r.records u d p n) = 0 := by
    filter_upwards [r.on_prefixes hu hd P hp] with n hn
    have hg (i : I) : G n i 0 0 ≠ 0 := by
      obtain ⟨_,h⟩ := (hd i).bounded
      exact r.denom_ne h _
    exact (form_zero Q (G n) hg).mpr hn
  obtain ⟨n,hn⟩ := (r.terminal hu hd hr hb hs p (form Q) hf).exists
  have hq := form_detects Q (G n) (fun i => r.state_det (d i) (u n+1)) hn
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rwa [map_zero]

theorem independent (ha : 1 ≤ a) (hu : Grid u) (hd : ∀ i, Sparse u a (d i))
    (hr : ∀ n i j, d i n + d j n = 2*a → d i n = d j n)
    (hb : ∀ i, ∃ᶠ n in atTop, d i n ≠ a)
    (hs : ∀ i j, i ≠ j → ∃ᶠ n in atTop, d i n ≠ d j n) :
    AlgebraicIndependent ℚ (fun i => value (d i)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  exact independent_finite (d := fun i : t => d i) ha hu (fun i => hd i)
    (fun n i j => hr n i j) (fun i => hb i)
    (fun i j hij => hs i j (fun h => hij (Subtype.ext h)))

end TruthMines.SparseFractions
