module

public import TruthMines.Results.EFunctions.Main
public import TruthMines.Results.EFunctions.Values
public import TruthMines.Results.MahlerPeriods.ProductDigits
public import TruthMines.Results.MahlerPeriods.ProductDisjoint

/-!
# Disjointness from Mahler values and digit complexity of E-values

The coefficient field in these applications includes strict E-values at
algebraic arguments with arbitrary algebraic Taylor coefficients in a
number field, by `IsStrict.mem`. We take relative algebraic closures on
both sides of the disjointness theorem.
-/

public section
noncomputable section

namespace TruthMines.EFunctions

open Core.NumberTheory.Transcendence MahlerPeriods MahlerPeriods.Digits Filter

theorem product_field : ProductField eExtension :=
  ⟨eField,fun [_] => productBound_of_integer integerProduct (fun z => z.property),
    extension_le⟩

/-- Linear disjointness over the algebraic numbers of the algebraic closures
of the combined Mahler field and the field of strict E-values. -/
theorem combined_disjoint : combinedField.acl.LinearDisjoint eExtension.acl :=
  product_field.combined_disjoint

variable {b : ℕ} {x : ℝ}

/-- Superlinear factor complexity in every integral base. -/
theorem complexity_growth (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic eExtension (x : ℂ)) :
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop :=
  product_field.complexity_growth hb hx ha

/-- Superlogarithmic Hamming distance, uniformly over words with linear
factor complexity. -/
theorem prefix_distance (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic eExtension (x : ℂ)) (K : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) →
      PrefixBound d N K → C * Real.log N < (distance b x d N : ℝ) :=
  product_field.prefix_distance hb hx ha K C

end TruthMines.EFunctions
