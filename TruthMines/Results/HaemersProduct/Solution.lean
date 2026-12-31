module

public import TruthMines.Results.HaemersProduct.Statement
import TruthMines.Results.HaemersProduct.Product
import TruthMines.Results.HaemersProduct.Transitive

/-!
# Proofs for categorical products and the fractional Haemers bound
-/

noncomputable section

open scoped Classical

namespace TruthMines.Results.HaemersProduct

open TruthMines.Core.Combinatorics TruthMines.Core.Combinatorics.FractionalHaemers

public theorem complete_factor.{u_1} : Claim.complete_factor.{u_1} := by
  intro V m _ _ G K _ hm
  refine le_antisymm (le_min ?_ ?_) (complete_lower G K hm)
  · exact mono K Prod.fst fun e => e.1
  · let Q : Rep (withClique G m) K Unit (Fin m) := {
      X := fun s => Matrix.of fun j _ => if j = s.2 then 1 else 0
      Y := fun s => Matrix.of fun _ j => if j = s.2 then 1 else 0
      self := by
        intro s
        ext i j
        simp [Matrix.mul_apply]
      edge := by
        intro s t e
        ext i j
        have hne : t.2 ≠ s.2 := (show s.2 ≠ t.2 from e.2).symm
        simp [Matrix.mul_apply, hne] }
    simpa using Q.bound_le Fintype.card_pos

/-- The categorical product identity whenever the second factor has
a clique reaching the smaller of the two bounds. -/
public theorem clique_threshold.{u_1} : Claim.clique_threshold.{u_1} := by
  intro V W m _ _ _ G H K _ hm f hf hc
  refine le_antisymm (le_min (mono K Prod.fst fun e => e.1) (mono K Prod.snd fun e => e.2)) ?_
  calc
    _ ≤ min (bound G K) m := le_min (min_le_left _ _) hc
    _ = bound (withClique G m) K := (complete_factor G K hm).symm
    _ ≤ _ := mono (G := withClique G m) (H := categorical G H) K
      (fun s => (s.1, f s.2)) fun e => ⟨e.1, hf _ _ e.2⟩

/-- Both factors are vertex-transitive. There is no restriction on
the field or on the clique numbers. -/
public theorem transitive_product.{u_1} : Claim.transitive_product.{u_1} := by
  intro V W _ _ _ _ G H K _ hG hH
  refine le_antisymm (le_min (mono K Prod.fst fun e => e.1) (mono K Prod.snd fun e => e.2)) ?_
  let t := min (bound G K) (bound H K)
  by_cases h : t ≤ 1
  · exact h.trans (one_le_bound _ _)
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨D, N, _, _, _, hd, ⟨P⟩, rfl⟩
  change t ≤ _
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < Fintype.card D)).mpr
  rcases le_total 2 t with ht | ht
  · exact transitive_estimate hG hH ht ((min_le_left _ _).trans closure_lower)
      ((min_le_right _ _).trans closure_lower) (P.map (algebraMap K (AlgebraicClosure K)))
  obtain ⟨u, v, e⟩ := has_edge ((lt_of_not_ge h).trans_le (min_le_left _ _))
  obtain ⟨w, z, f⟩ := has_edge ((lt_of_not_ge h).trans_le (min_le_right _ _))
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (Fintype.card D : ℝ))).trans ?_
  exact_mod_cast edge_cost P (u := (u,w)) (v := (v,z)) ⟨e, f⟩

end TruthMines.Results.HaemersProduct
