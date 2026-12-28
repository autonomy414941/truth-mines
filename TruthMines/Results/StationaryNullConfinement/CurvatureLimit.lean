module

public import TruthMines.Results.StationaryNullConfinement.CompactPhase
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence

/-! Freezing all but one slot reduces a moving multilinear contraction
to computing finitely many limits on smooth sections through a chart. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {p : M}

section

/-- Convergence in the genuine tangent bundle, keeping the common
moving base explicit. -/
def Over (x : ℕ → M) (p : M) (v : (n : ℕ) → TangentSpace I₀ (x n))
    (w : TangentSpace I₀ p) :=
  Tendsto (fun n => TotalSpace.mk' E (x n) (v n)) atTop (𝓝 (TotalSpace.mk' E p w))

variable {x : ℕ → M} {v : (n : ℕ) → TangentSpace 𝓘(ℝ,E) (x n)}
  {w : TangentSpace 𝓘(ℝ,E) p}

def coords (p q : M) : TangentSpace I₀ q →ₗ[ℝ] E :=
  (trivializationAt E (TangentSpace I₀) p).linearMapAt ℝ q

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Over.base (cv : Over x p v w) : Tendsto x atTop (𝓝 p) :=
  (continuous_proj E (TangentSpace I₀ : M → Type _)).continuousAt.tendsto.comp cv

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem coords_iff (cx : Tendsto x atTop (𝓝 p)) :
    Over x p v w ↔ Tendsto (fun n => coords p (x n) (v n)) atTop (𝓝 (coords p p w)) := by
  let e := trivializationAt E (TangentSpace I₀) p
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) _
  let z := fun n => TotalSpace.mk' E (x n) (v n)
  let u := TotalSpace.mk' E p w
  have eq : (fun n => coords p (x n) (v n)) =ᶠ[atTop] fun n => (e (z n)).2 := by
    filter_upwards [cx.eventually (e.open_baseSet.eventually_mem pb)] with n hn
    change e.linearMapAt ℝ (x n) (v n) = _
    rw [e.coe_linearMapAt_of_mem (R := ℝ) hn]
  rw [tendsto_congr' eq, show coords p p w = (e u).2 by
    change e.linearMapAt ℝ p w = _
    rw [e.coe_linearMapAt_of_mem (R := ℝ) pb]]
  exact ⟨fun h => (e.continuousAt (x := u) (e.mem_source.mpr pb)).snd.tendsto.comp h,
    fun t => tangent_limit cx t⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Over.smul (cv : Over x p v w) {a : ℕ → ℝ} {b : ℝ}
    (ca : Tendsto a atTop (𝓝 b)) :
    Over x p (fun n => a n • v n) (b • w) := by
  rw [coords_iff cv.base]
  simp only [map_smul]
  exact ca.smul ((coords_iff cv.base).mp cv)

omit [CompleteSpace E] [T2Space M] in
theorem vary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (cv : Over x p v w)
    (L : (n : ℕ) → TangentSpace I₀ (x n) →ₗ[ℝ] F) (B : TangentSpace I₀ p →ₗ[ℝ] F)
    (h : ∀ a : TangentSpace I₀ p, Tendsto (fun n => L n (extend E a (x n)))
      atTop (𝓝 (B a))) :
    Tendsto (fun n => L n (v n)) atTop (𝓝 (B w)) := by
  let e := trivializationAt E (TangentSpace I₀) p
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) _
  let A := e.continuousLinearEquivAt ℝ p pb
  let b := Module.finBasis ℝ E
  let y i := A.symm (b i)
  have copy (q : M) (hq : q ∈ e.baseSet) (i) :
      coords p q (extend E (y i) q) = b i := by
    have a : (e (TotalSpace.mk' E p (y i))).2 = b i := A.apply_symm_apply _
    change e.linearMapAt ℝ q (e.symm q (e (TotalSpace.mk' E p (y i))).2) = _
    rw [a]
    rw [e.coe_linearMapAt_of_mem (R := ℝ) hq]
    simp [hq]
  have expand (q : M) (hq : q ∈ e.baseSet) (s : TangentSpace I₀ q)
      (R : TangentSpace I₀ q →ₗ[ℝ] F) :
      ∑ i, b.repr (coords p q s) i • R (extend E (y i) q) = R s := by
    simp_rw [← map_smul, ← map_sum]
    apply congrArg R
    have inj : Function.Injective (coords (E := E) p q) := by
      unfold coords
      rw [e.linearMapAt_def_of_mem (R := ℝ) hq]
      exact (e.linearEquivAt ℝ q hq).injective
    apply inj
    simp only [map_sum,map_smul,copy q hq,b.sum_repr]
  have part (i) := ((b.coord i).continuous_of_finiteDimensional.continuousAt.tendsto.comp
    ((coords_iff cv.base).mp cv)).smul (h (y i))
  have endpt : (∑ i, b.repr (coords p p w) i • B (y i)) = B w := by
    simpa only [extend_apply_self] using expand p pb w B
  rw [← endpt]
  apply (tendsto_finsetSum _ (fun i _ => part i)).congr'
  filter_upwards [cv.base.eventually (e.open_baseSet.eventually_mem pb)] with n hn
  exact expand _ hn (v n) (L n)

end

/-! Continuity along a moving frame. Smooth local fields are handled
by Core's covariant curvature theory, with no coordinate formula assumed. -/

section

variable {x : ℕ → M} {u v w : (n : ℕ) → TangentSpace 𝓘(ℝ,E) (x n)}
  {a b c : TangentSpace 𝓘(ℝ,E) p}

omit [T2Space M] in
theorem curvature_limit (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (cu : Over x p u a) (cv : Over x p v b) (cw : Over x p w c) :
    Over x p (fun i => curvatureTensor D hs ht (x i) (u i) (v i) (w i))
      (curvatureTensor D hs ht p a b c) := by
  let R := curvatureTensor D hs ht
  rw [coords_iff cu.base]
  refine vary cu
    (fun n => (coords p (x n)).comp (((R (x n)).flip (v n)).flip (w n)).toLinearMap)
    ((coords p p).comp (((R p).flip b).flip c).toLinearMap) ?_
  intro A
  let X := extend E A
  refine vary cv
    (fun n => (coords p (x n)).comp (((R (x n) (X (x n))).flip (w n))).toLinearMap)
    ((coords p p).comp ((R p A).flip c).toLinearMap) ?_
  intro B
  let Y := extend E B
  refine vary cw
    (fun n => (coords p (x n)).comp (R (x n) (X (x n)) (Y (x n))).toLinearMap)
    ((coords p p).comp (R p A B).toLinearMap) ?_
  intro C
  let Z := extend E C
  obtain ⟨s₁,u₁,h₁⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E A
  obtain ⟨s₂,u₂,h₂⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E B
  obtain ⟨s₃,u₃,h₃⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E C
  let U := interior (s₁ ∩ s₂ ∩ s₃)
  have near : U ∈ 𝓝 p := interior_mem_nhds.mpr (inter_mem (inter_mem u₁ u₂) u₃)
  have sm := riemannOnFields_contMDiffOn D hs ht (show IsOpen U from isOpen_interior) X Y Z
    (h₁.mono (fun _ h => (interior_subset h).1.1))
    (h₂.mono (fun _ h => (interior_subset h).1.2))
    (h₃.mono (fun _ h => (interior_subset h).2))
  let W := riemannOnFields D hs ht X Y Z
  have cR : Over x p (fun n => W (x n)) (W p) :=
    (sm.contMDiffAt near).continuousAt.tendsto.comp cu.base
  have atp : W p = R p A B C := by
    simp only [W,riemannOnFields,X,Y,Z,extend_apply_self,R]
  rw [atp] at cR
  exact (coords_iff cu.base).mp cR

end

end TruthMines.Results.StationaryNullConfinement
