module

public import TruthMines.Results.AngularFrobenius.GlobalDet

/-! # A polynomial relation from vanishing evaluation minors -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Module Polynomial Finset

variable {d : ℕ} {α : Type}

theorem annihilator (v : α → Fin d → ℂ)
    (h : ∀ u : Fin d → α, (Matrix.of fun i j => v (u j) i).det = 0) :
    ∃ c : Fin d → ℂ, c ≠ 0 ∧ ∀ x, ∑ i, c i * v x i = 0 := by
  classical
  let B := Pi.basisFun ℂ (Fin d)
  have ht : Submodule.span ℂ (Set.range v) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    obtain ⟨s, hs, hsp, hi⟩ := exists_linearIndependent ℂ (Set.range v)
    let b := Basis.mk hi (by rw [Subtype.range_coe, hsp, he])
    let e := b.indexEquiv B
    have hv (i : Fin d) : (b.reindex e) i ∈ Set.range v := by
      rw [Basis.reindex_apply, show b _ = _ from Basis.mk_apply _ _ _]
      exact hs (e.symm i).property
    choose u hu using (show ∀ i, ∃ x, v x = (b.reindex e) i from hv)
    apply (B.isUnit_det (b.reindex e)).ne_zero
    rw [Basis.det_apply, ← h u]
    congr 1
    ext i j
    simp only [Basis.toMatrix_apply, B, Pi.basisFun_repr, Matrix.of_apply, hu]
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ ht
  let c := fun i => f (B i)
  have hh (x : Fin d → ℂ) : ∑ i, c i * x i = f x := by
    calc
      _ = f (∑ i, B.repr x i • B i) := by
        rw [map_sum]
        simp only [map_smul, B, Pi.basisFun_repr, smul_eq_mul, c, mul_comm]
      _ = _ := by rw [B.sum_repr]
  refine ⟨c, ?_, fun x => (hh _).trans (LinearMap.mem_ker.mp
    (hker (Submodule.subset_span (mem_range_self x))))⟩
  intro h0
  apply hf
  apply LinearMap.ext
  intro x
  rw [← hh, h0]
  simp

end TruthMines.Results.AngularFrobenius
