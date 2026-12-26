module

public import TruthMines.Results.MorreyFlatRowSupport.BalancedCost
import Mathlib.Tactic.Linarith

/-! The flat-slice supporting minorant is the analytic consequence of the
same finite-tree construction, not a separate blow-up assumption. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

private theorem normalize_rank_one {S : Set Mat₂} {F : Mat₂ → ℝ}
    (hF : RankOneConvexOn S F) (c : ℝ) (b : Row →ₗ[ℝ] ℝ) :
    RankOneConvexOn S (fun A => F A-c-b (A 1)) := by
  intro A hA B hB hdet t ht
  have he : ((1-t) • A + t • B) 1 = (1-t) • A 1 + t • B 1 := rfl
  let C : Mat₂ := (1-t) • A + t • B
  change F C - c - b (C 1) ≤ (1-t)*(F A-c-b (A 1)) + t*(F B-c-b (B 1))
  have e : b (C 1) = (1-t)*b (A 1) + t*b (B 1) := by
    change b (((1-t) • A+t • B : Mat₂) 1) = _
    rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h : F C ≤ (1-t)*F A+t*F B := hF A hA B hB hdet t ht
  rw [e]
  linarith only [h]

/-- One polyaffine minorant simultaneously touches the entire affine slice;
the row domains may be arbitrary nonempty open convex sets. -/
theorem flatRowPolyaffineSupport :
  ∀ (P K : Set Row) (F : Mat₂ → ℝ) (p₀ : Row) (c : ℝ) (b : Row →ₗ[ℝ] ℝ),
    IsOpen P → Convex ℝ P → p₀ ∈ P → IsOpen K → Convex ℝ K → K.Nonempty →
    RankOneConvexOn (rowCylinder P K) F →
    (∀ q ∈ K, F (rows p₀ q) = c + b q) →
    ∃ (a : Row →ₗ[ℝ] ℝ) (d : ℝ), ∀ p ∈ P, ∀ q ∈ K,
      c + b q + a (p - p₀) + d * (rows (p - p₀) q).det ≤ F (rows p q) := by
  intro P K F p₀ c b hPo hP hp hKo hK hne hF hrow
  let G := fun A : Mat₂ => F A - c - b (A 1)
  have zero (A : Mat₂) (hA : A ∈ rowCylinder P K) (hf : A 0 = p₀) : G A = 0 := by
    have h : rows p₀ (A 1) = A := by rw [← hf,ForestNode.rows_self]
    have he := hrow (A 1) hA.2
    rw [h] at he
    simp [G,he]
  obtain ⟨L,hL⟩ := weighted_support (minorVector (P:=P) (K:=K) p₀)
    (fun i : RowIndex P K => G i.val) (balanced_cost hP hK hKo hp G
      (normalize_rank_one hF c b) zero) (minorVector_covers hPo hp hKo hne)
  refine ⟨L.comp (LinearMap.inl ℝ Row ℝ),L (0,1),?_⟩
  intro p hp q hq
  let i : RowIndex P K := ⟨rows p q,⟨hp,hq⟩⟩
  have e (u : Row) (s : ℝ) : L (u,s) = L (u,0) + s * L (0,1) := by
    have he : (u,s) = (u,0) + s • (0,1) := by simp
    rw [he,map_add,map_smul,smul_eq_mul]
  have h := hL i
  change L (p-p₀,area (p-p₀) q) ≤ F (rows p q)-c-b q at h
  rw [e,area_eq_det] at h
  change c+b q+L (p-p₀,0)+L (0,1)*(rows (p-p₀) q).det ≤ _
  linarith

end TruthMines.Results.MorreyFlatRowSupport
end
