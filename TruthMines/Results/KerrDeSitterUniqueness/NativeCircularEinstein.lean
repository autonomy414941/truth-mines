module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCircularMetric
import Mathlib.Tactic

/-! # The actual manifold Ricci tensor agrees with the frozen hypothesis

Both coordinate systems use exactly the same circular block metric
and all of its derivatives. The common block Ricci formula identifies
their curvatures, retaining every horizontal and mixed entry. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Matrix
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeCircular
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

theorem manifold_ricci_eq_frozen (S:Space)
    (D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:exterior→Type _))
    (hc:(metric S).Compatible D)(ht:D.torsion=0)(p:exterior)(i j:CircularSlot):
    CurvatureOperator.ricciTensor D ((metric S).compatible_torsionFree_smooth D hc ht) ht p
      (coordinateField chart i p) (coordinateField chart j p)=
      S.Λ*(metric S).form p (coordinateField chart i p) (coordinateField chart j p):=by
  let y:=proj (chart p)
  have hy:y∈Exterior:=p.2
  let q:=orbitSample y
  have qEq:orbitProj q=y:=orbitProj_sample y
  have qE:q∈exteriorRectDomain4:=hy
  have r:=S.einstein_de_sitter q qE (slotIndex i) (slotIndex j)
  change ricci4 S.metric4 q (slotIndex i) (slotIndex j)=S.Λ*S.metric4 q (slotIndex i) (slotIndex j) at r
  have rr:=orbit_ricci (Q S) (G S) (regularBlocks S) q (by rw [qEq];exact hy)
    (fun a b c=>by rw [qEq];exact orbit_symbol_diff S hy a b c) i j
  rw [qEq] at rr
  rw [metric_eq S,rr] at r
  have bb:blockLift (Q S) (G S) q (slotIndex i) (slotIndex j)=M S p.1 i j:=by
    simp [blockLift,Matrix.submatrix_apply,q,y,M,blockRepresentative,chart_eq_val,orbitSample]
  rw [bb] at r
  rw [metric_basis]
  rw [native_ricci_all_blocks (metric S) D hc ht _ chart chart_atlas (regularBlocks S)
    (chart_source p) hy (metric_represents S p) (orbit_symbol_diff S hy) j i]
  rw [←r]
  apply Finset.sum_congr rfl
  intro a _
  -- Both sides use the same orbit derivative and block symbols.
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem manifold_ricci_einstein (S:Space)
    (D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:exterior→Type _))
    (hc:(metric S).Compatible D)(ht:D.torsion=0)(p:exterior)
    (v w:TangentSpace I₀ p):
    CurvatureOperator.ricciTensor D ((metric S).compatible_torsionFree_smooth D hc ht) ht p v w=
      S.Λ*(metric S).form p v w:=by
  let R:=CurvatureOperator.ricciTensor D ((metric S).compatible_torsionFree_smooth D hc ht) ht p
  let B:=S.Λ • (metric S).form p
  obtain ⟨b,hb,_⟩:=native_chart_basis chart chart_atlas (chart_source p)
  have H(i j:CircularSlot):R (b i) (b j)=B (b i) (b j):=by
    rw [hb,hb]
    change _=S.Λ*(metric S).form p _ _
    exact manifold_ricci_eq_frozen S D hc ht p i j
  have L:R.toLinearMap=B.toLinearMap:=by
    apply b.ext
    intro i
    apply ContinuousLinearMap.ext
    intro t
    have K:(R (b i)).toLinearMap=(B (b i)).toLinearMap:=
      b.ext fun j=>H i j
    exact LinearMap.congr_fun K t
  exact DFunLike.congr_fun (LinearMap.congr_fun L v) w

end TruthMines.Results.KerrDeSitterUniqueness.NativeCircular
