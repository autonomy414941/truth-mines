module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.ExtendedEntries
public import TruthMines.Core.Geometry.Hodge.Semiregularity.Variation

/-!
# The moving ideal on a projective module

Pull a scalar step back along each matrix entry of the fixed
endomorphism corner. The covariant differential preserves the
resulting subspace, even if curvature ceases to belong to it.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.CurvedAlgebra

open TensorProduct

variable {K B R ι : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  [Fintype ι] [DecidableEq ι]
  {A : CurvedAlgebra K R} {a : Matrix ι ι R} {ha : a ∈ A.matrixDegree ι 1}
  (p : ((A.matrices ι).connect ha).Parallel)
  {m J : Ideal B} (v : A.Variation m) (I : A.DifferentialIdeal)

namespace Parallel

/-- Entrywise pullback of a scalar subspace. -/
def entries (W : Submodule K (B ⊗[K] R)) : Submodule K (B ⊗[K] p.End) where
  carrier := {x | ∀ i j, p.entryB i j x ∈ W}
  zero_mem' _ _ := by rw [map_zero]; exact W.zero_mem
  add_mem' hx hy i j := by rw [map_add]; exact W.add_mem (hx i j) (hy i j)
  smul_mem' b _ hx i j := by rw [map_smul]; exact W.smul_mem b (hx i j)

theorem entries_special (hs : Small m J)
    (hF : p.F.val ∈ (I.sub.matrix : Submodule K (Matrix ι ι R))) :
    p.entries (v.term I.sub) ⊓ coefficients J (⊤ : Submodule K p.End) =
      coefficients J (endomorphisms I ha p hF).I := by
  have e := (v.framing I.sub).special hs
  refine le_antisymm ?_ ?_
  · rintro x ⟨hx,hc⟩
    apply coefficients.of_extract hc
    intro l i j
    have ht : p.entryB i j x ∈ coefficients J (⊤ : Submodule K R) := by
      refine coefficients.induction (p := fun y => p.entryB i j y ∈
        coefficients J (⊤ : Submodule K R)) hc ?_ ?_
      · intro b hb y _
        rw [entry_tmul]
        exact coefficients.tmul hb Submodule.mem_top
      · intro y z hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
    have hv : p.entryB i j x ∈ coefficients J I.sub := by
      rw [← e]
      exact ⟨hx i j,ht⟩
    change p.entry i j (extract B l x) ∈ I.sub
    rw [← extract_lTensor]
    exact coefficients.extract_mem l hv
  · intro x hx
    refine ⟨?_,coefficients.mono le_rfl le_top hx⟩
    apply coefficients.induction hx
    · intro b hb r hr i j
      have he := coefficients.tmul hb (show r.val i j ∈ I.sub from hr i j)
      rw [← e] at he
      rw [entry_tmul]
      exact he.1
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy

theorem entries_stable (hi : v.Stable I.sub) {x : B ⊗[K] p.End}
    (hx : x ∈ p.entries (v.term I.sub)) :
    p.D.lTensor B x ∈ p.entries (v.term I.sub) := by
  intro i j
  rw [p.entry_diff]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (hi _ (hx i j))
    (Submodule.sum_mem _ fun r _ => v.mul_left I _ (hx r j)))
    (Submodule.sum_mem _ fun r _ => v.mul_right I (v.sign I (hx i r)) _)

theorem entries_project (n : ℤ) {x : B ⊗[K] p.End}
    (hx : x ∈ p.entries (v.term I.sub)) :
    (GradedAlgebra.proj p.degree n).lTensor B x ∈ p.entries (v.term I.sub) := by
  intro i j
  rw [p.entry_project]
  exact v.project I n (hx i j)

/-- The quotient by the deformed positive step. -/
def moving (hF : p.F.val ∈ (I.sub.matrix : Submodule K (Matrix ι ι R)))
    (hs : Small m J) (hi : v.Stable I.sub) :
    (endomorphisms I ha p hF).MovingIdeal J where
  sub := p.entries (v.term I.sub)
  stable _ hx := p.entries_stable v I hi hx
  bracket x _ y hy := by
    intro i j
    change p.entryB i j (p.algebra.s.toLinearMap.lTensor B y * x - x*y) ∈ v.term I.sub
    rw [map_sub,p.entry_mul,p.entry_mul]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r _ => ?_)
      (Submodule.sum_mem _ fun r _ => v.mul_left I _ (hy r j))
    rw [p.entry_sign]
    exact v.mul_right I (v.sign I (hy i r)) _
  special := p.entries_special v I hs hF

end Parallel
end TruthMines.Core.Geometry.Hodge.Semiregularity.CurvedAlgebra
