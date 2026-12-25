module

public import TruthMines.Results.TotallyRealFiniteFold.NaturalTest
public import TruthMines.Results.TotallyRealFiniteFold.PellPolynomial

/-!
# Finite-fold definition of the natural numbers

The parameters range over a finite set at fixed input. At fixed parameters
there are only finitely many possible outputs of the height test. These
are exactly the two remaining projections.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold.FF

open NumberField

variable {α : Type*} {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

theorem good {S : Finset (EC K)} (r q : ℕ) {N : ℕ} (hn : Threshold K N)
    (hs : ∀ J : 𝓞 K, {H | Window S J H}.Finite)
    {t : (α → 𝓞 K) → 𝓞 K} (ht : PolyFn t)
    {A : (α → 𝓞 K) → InfinitePlace K → 𝓞 K} (hA : ∀ i, PolyFn (fun z => A z i)) :
    FF fun z => Good S r q N (t z) (A z) := by
  have hc : PolyFn fun z => scale (A z) :=
    PolyFn.sum (h := fun i z => A z i ^ 2) (fun i => (hA i).pow 2)
  have he : PolyFn fun z => (places K : 𝓞 K) * (16 * (1 + t z ^ 2)) ^ places K := by fun_prop
  unfold Good
  refine FF.and (nonneg ht) (FF.and ?_ ?_)
  · simpa only [map_mul, map_natCast, map_ofNat, map_add, map_one, map_pow] using below he hc
  · apply FF.ex
    · refine FF.and (window S ((hc.pow r).reindex Sum.inl) (PolyFn.proj _)) ?_
      apply FF.all
      intro v
      exact double_pell q hn v ((hA v).reindex Sum.inl) (ht.reindex Sum.inl) (PolyFn.proj _)
    · exact fun z => (hs _).subset fun _ h => h.1

/-- Natural-number variables in a system over the ring of integers
of a totally real field can be imposed with finite fibers. -/
theorem natural {t : (α → 𝓞 K) → 𝓞 K} (ht : PolyFn t) :
    FF fun z => ∃ n : ℕ, t z = n := by
  obtain ⟨S, r, q, N, n₀, hn, hs, hf, he⟩ := natural_test K
  have hh : FF fun z => ∃ A, Good S r q N (t z + n₀) A := by
    apply FF.project
    · exact good r q hn hs ((ht.add (PolyFn.const _)).reindex Sum.inl)
        (A := fun z => z ∘ Sum.inr) (fun v => PolyFn.proj _)
    · exact fun z => hf _
  exact ((nonneg ht).and hh).congr fun z => (he (t z)).symm

end TruthMines.Results.TotallyRealFiniteFold.FF
