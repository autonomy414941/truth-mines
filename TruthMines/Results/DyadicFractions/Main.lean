module

public import TruthMines.Results.DyadicFractions.Binary
public import TruthMines.Results.DyadicFractions.Prefixes
public import TruthMines.Results.SparseFractions.Main

/-!
# Algebraic independence with arbitrary binary choices on a doubling grid

The exact criterion is infinite activity of every row and infinitely
many distinctions for each pair. The sets of such indices need not
have any positive density, uniformity, or return-time bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.GeometricFractions TruthMines.SparseFractions TruthMines.Core.NumberTheory.ContinuedFractions
open TruthMines.Core.NumberTheory.Transcendence TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open MvPolynomial

variable {a b : ℤ} {I : Type} {u : ℕ → ℕ} {d : I → ℕ → ℤ}

private theorem finite [Fintype I] (ha : 1 ≤ a) (hab : a < b) (he : 2*(b-a)^2 ≠ a^2+4)
    (hu : Doubling u) (hd : ∀ i, Sparse u a (d i)) (hb : Binary u a b d)
    (ht : DistinctTails a d) : AlgebraicIndependent ℚ (fun i => value (d i)) := by
  obtain ⟨K,_,_,r,hr⟩ := generated_exists ha
  rw [algebraicIndependent_iff]
  intro P hp
  let Q := P.map (algebraMap ℚ K)
  let p : I × Fin Q.totalDegree → I := Prod.fst
  have hq : eval₂Hom r.σ (fun i => value (d i)) Q = 0 := by
    let v := fun i => value (d i)
    have h : (eval₂Hom r.σ v).comp (MvPolynomial.map (algebraMap ℚ K)) =
        (aeval v : MvPolynomial I ℚ →ₐ[ℚ] ℝ).toRingHom := by
      ext i <;> simp
    exact (DFunLike.congr_fun h P).trans hp
  obtain ⟨_,hs⟩ := short_records hr hu.geometric.spaced hd p
  obtain ⟨h₁,h₂⟩ := masks hu hd hb ht
  have hf := on_prefixes hr hu.geometric hd (hb.floor hab) Q hq
  obtain ⟨n,hn⟩ := ((evolution r hu hd hb hab he p).free hs h₁ h₂ (form Q) hf).exists
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [map_zero]
  apply form_detects Q (fun i => r.state (d i) (u n+1)) (fun i => r.state_det _ _)
  intro w
  rw [assembled,pack_mul]
  exact hn w

/-- On a doubling grid the two evident obstructions are exhaustive.
The numerical restriction holds for every b > 1 when a = 1. -/
theorem independent_iff (ha : 1 ≤ a) (hab : a < b) (he : 2*(b-a)^2 ≠ a^2+4)
    (hu : Doubling u) (hd : ∀ i, Sparse u a (d i)) (hb : Binary u a b d) :
    AlgebraicIndependent ℚ (fun i => value (d i)) ↔ DistinctTails a d := by
  refine ⟨distinct_of_independent ha (fun i => (hd i).bounded),fun ht => ?_⟩
  apply algebraicIndependent_of_finite_type
  intro t h
  let := h.fintype
  exact finite (d := fun i : t => d i) ha hab he hu (fun i => hd i) (fun n i => hb n i)
    ⟨fun i => ht.1 i,fun i j h => ht.2 i j (fun e => h (Subtype.ext e))⟩

theorem over_iff {K : IntermediateField qbar ℂ} (hK : ProductField K)
    (ha : 1 ≤ a) (hab : a < b) (he : 2*(b-a)^2 ≠ a^2+4)
    (hu : Doubling u) (hd : ∀ i, Sparse u a (d i)) (hb : Binary u a b d) :
    AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) ↔ DistinctTails a d :=
  (over_of_linear hK (fun i => (hd i).bounded) (fun i => hu.geometric.spaced.linear (hd i))).trans
    (independent_iff ha hab he hu hd hb)

end TruthMines.DyadicFractions
