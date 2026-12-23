module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.MovingPeriod
public import TruthMines.Core.Geometry.Hodge.Semiregularity.Strictness

/-!
# Period spaces from strictness on the central fibre

There is no base-change assumption here. Degreewise compatibility
of the period target with the kernel of the extension follows from
a trivialization of the varying subspace and filtered primitives
on the central fibre.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open DirectSum TensorProduct

variable {K B R V : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  [AddCommGroup V] [Module K V]
  {P : Pair K R} {m J : Ideal B} {k : ℕ} {T : P.Trace V}
  {Q : Pair.QuotientData T.degree T.d}
  {W : Submodule K (B ⊗[K] V)}

namespace Pair.Trace

theorem projected_exact (T : P.Trace V) (i : ℤ) (u : V) :
    (decompose T.degree (T.d u) i : V) ∈ (T.degree (i-1)).map T.d := by
  induction u using Decomposition.inductionOn T.degree with
  | zero => simp
  | @homogeneous j u =>
    by_cases e : j+1 = i
    · subst i
      rw [decompose_of_mem_same _ (T.raises j _ u.property)]
      exact ⟨u.val,by rw [add_sub_cancel_right]; exact u.property,rfl⟩
    · rw [decompose_of_mem_ne _ (T.raises j _ u.property) e]
      exact Submodule.zero_mem _
  | add a b ha hb =>
    rw [map_add,decompose_add,DirectSum.add_apply,Submodule.coe_add]
    exact Submodule.add_mem _ ha hb

theorem boundary_iff {v : V} {i : ℤ} (hv : v ∈ T.degree i) :
    v ∈ Q.N ⊔ LinearMap.range T.d ↔ v ∈ Q.coboundaries i := by
  constructor
  · intro h
    obtain ⟨w,hw,_,⟨u,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    have ht := Submodule.add_mem_sup (Q.graded i w hw) (T.projected_exact i u)
    rwa [← Submodule.coe_add, ← DirectSum.add_apply, ← decompose_add, e,
      decompose_of_mem_same _ hv] at ht
  · intro h
    obtain ⟨w,hw,_,⟨u,_,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.add_mem_sup hw (LinearMap.mem_range_self _ _)

end Pair.Trace

namespace Framing

variable (F : Framing m Q.N W)
  (hd : Q.N ⊓ LinearMap.range T.d ≤ Q.N.map T.d)
  (hw : ∀ a ∈ W, T.d.lTensor B a ∈ W) (hn : IsNilpotent m) (hs : Small m J)

include F hd hw hn hs in
theorem strict_degree (i : ℤ) :
    (W ⊔ LinearMap.range (T.d.lTensor B)) ⊓ coefficients J (T.degree i) =
      coefficients J (T.degree i ⊓ Q.coboundaries i) := by
  apply le_antisymm
  · intro v h
    have hh : v ∈ coefficients J (Q.N ⊔ LinearMap.range T.d) := by
      rw [← F.strict hd hw hn hs]
      exact ⟨h.1,coefficients.mono le_rfl le_top h.2⟩
    apply coefficients.of_extract (coefficients.mono le_rfl le_top h.2)
    intro l
    have hv := coefficients.extract_mem l h.2
    exact ⟨hv,(Pair.Trace.boundary_iff hv).mp (coefficients.extract_mem l hh)⟩
  · intro v h
    have ht : v ∈ coefficients J (Q.N ⊔ LinearMap.range T.d) :=
      coefficients.mono (U := T.degree i ⊓ Q.coboundaries i) le_rfl
        (fun _ hg => (Pair.Trace.boundary_iff hg.1).mpr hg.2) h
    rw [← F.strict hd hw hn hs] at ht
    exact ⟨ht.1,coefficients.mono le_rfl inf_le_left h⟩

variable {M : P.MovingIdeal J}

/-- Supply an honest de Rham period space, with only central-fibre
strictness and a framing of the varying subcomplex. -/
def periodSpace (F : Framing m Q.N W)
    (hd : Q.N ⊓ LinearMap.range T.d ≤ Q.N.map T.d)
    (hw : ∀ a ∈ W, T.d.lTensor B a ∈ W) (hn : IsNilpotent m) (hs : Small m J)
    (hp : ∀ r ∈ M.sub, r ∈ coefficients (⊤ : Ideal B) (P.degree 2) →
      T.tr.lTensor B (r^(k+1)) ∈ W) :
    M.PeriodSpace T k Q where
  sub := W ⊔ LinearMap.range (T.d.lTensor B)
  exact_mem _ := Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
  power_mem r hr he := Submodule.mem_sup_left (hp r hr he)
  strict := F.strict_degree hd hw hn hs _

end Framing
end TruthMines.Core.Geometry.Hodge.Semiregularity
