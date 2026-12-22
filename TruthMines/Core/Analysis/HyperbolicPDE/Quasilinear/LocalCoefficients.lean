module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.FriedrichsTransport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Localize the actual smooth coefficients while preserving symmetric principal matrices -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Function Finset Set Topology MeasureTheory
open scoped ContDiff InnerProductSpace
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

section Localization
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite-dimensional spacetime/state coefficient on an arbitrary open chart has a
smooth global extension which is exactly the original coefficient near the datum and a
specified constant off a compact set in that chart. Every homogeneous linear constraint
holds globally if it holds on the chart and on the background. All perturbation jet
bounds follow from the construction, not from auxiliary assumptions on the caller. -/
theorem localize_constrained_coefficient {U:Set E} (openU:IsOpen U) {x:E} (hx:x∈U)
    {f:E→F} (sf:ContDiffOn ℝ ∞ f U) (L:Submodule ℝ F) (b:F) (hb:b∈L)
    (hf:∀y∈U,f y∈L) :
    ∃ (O K:Set E) (g:E→F),IsOpen O ∧ x∈O ∧ O⊆U ∧ IsCompact K ∧ K⊆U ∧
      ContDiff ℝ ∞ g ∧ EqOn g f O ∧ (∀y∉K,g y=b) ∧ (∀y,g y∈L) ∧
      ∀ r:ℕ,∃M:ℝ,∀y,‖iteratedFDeriv ℝ r (fun z=>g z-b) y‖≤M := by
  obtain ⟨a,sub,comp,da,_,ax⟩:=exists_contDiff_tsupport_subset (n:=⊤) (openU.mem_nhds hx)
  let χ:=fun y=>Real.smoothTransition (2*a y)
  have dχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul da)
  let K:=tsupport a
  let O:=U∩{y|1/2<a y}
  let g:=fun z=>b+χ z • (f z-b)
  have hO : IsOpen O := openU.inter (isOpen_lt continuous_const da.continuous)
  have near (y:E) (hy:y∈O) : g y=f y := by
    have hχ : χ y=1:=Real.smoothTransition.one_of_one_le (by have h:(1:ℝ)/2<a y:=hy.2; linarith)
    simp only [g,hχ,one_smul]
    abel
  have zero (y:E) (hy:y∉K) : g =ᶠ[𝓝 y] fun _=>b := by
    have h0 : a =ᶠ[𝓝 y] fun _=>0 := notMem_tsupport_iff_eventuallyEq.mp hy
    filter_upwards [h0] with z hz
    have hχ : χ z=0:=Real.smoothTransition.zero_of_nonpos (by rw [hz];norm_num)
    simp only [g,hχ,zero_smul,add_zero]
  have dg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.2
    intro y
    by_cases hy:y∈K
    · exact contDiffAt_const.add (dχ.contDiffAt.smul ((sf.contDiffAt (openU.mem_nhds (sub hy))).sub contDiffAt_const))
    · exact contDiffAt_const.congr_of_eventuallyEq (zero y hy)
  have range (y:E) : g y∈L := by
    by_cases h:y∈K
    · exact L.add_mem hb (L.smul_mem _ (L.sub_mem (hf _ (sub h)) hb))
    · rw [(zero y h).self_of_nhds]; exact hb
  have supp : HasCompactSupport (fun z=>g z-b) := by
    apply comp.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport a)
    intro y hy
    by_contra hn
    exact hy (by change g y-b=0; rw [(zero y hn).self_of_nhds,sub_self])
  refine ⟨O,K,g,hO,⟨hx,by change (1:ℝ)/2<a x;rw [ax];norm_num⟩,inter_subset_left,comp,sub,
    dg,near,fun y hy=>(zero y hy).self_of_nhds,range,?_⟩
  intro r
  exact (supp.iteratedFDeriv (𝕜:=ℝ) r).exists_bound_of_continuous
    ((dg.sub contDiff_const).continuous_iteratedFDeriv (by exact_mod_cast le_top))

end Localization

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Jet" => EuclideanSpace ℝ (Option (Fin 3)×ι)
local notation "Pivot" => Lp Val 2 μ
local notation "Packed" => Lp Jet 2 μ
local notation "Phase" => (ℝ×X)×Val
local notation "Coeffs" => (Fin 3→Val→L[ℝ]Val)×Val


/-- Local smooth symmetric matrices and an arbitrary lower-order source extend
together on one spacetime/state neighborhood. The exterior principal matrices
are the genuine symmetric matrices at the reference point and the exterior
forcing is zero. No spatial compactness or vanishing is imposed on the given
local coefficients. All jets of the joint exterior perturbation are bounded. -/
theorem localize_symmetric_transport {O:Set Phase} (openO:IsOpen O) {p₀:Phase} (inO:p₀∈O)
    (A:Fin 3→Phase→Val→L[ℝ]Val) (b:Phase→Val)
    (sa:∀j,ContDiffOn ℝ ∞ (A j) O) (sb:ContDiffOn ℝ ∞ b O)
    (sym:∀p∈O,∀j,(A j p).toLinearMap.IsSymmetric) :
    ∃(U K:Set Phase) (A':Fin 3→Phase→Val→L[ℝ]Val) (b':Phase→Val),
      IsOpen U ∧ p₀∈U ∧ U⊆O ∧ IsCompact K ∧ K⊆O ∧
      (∀j,ContDiff ℝ ∞ (A' j)) ∧ ContDiff ℝ ∞ b' ∧
      (∀p∈U,(∀j,A' j p=A j p) ∧ b' p=b p) ∧
      (∀p∉K,(∀j,A' j p=A j p₀) ∧ b' p=0) ∧
      (∀p j,(A' j p).toLinearMap.IsSymmetric) ∧
      ∀r:ℕ,∃M:ℝ,∀p,‖iteratedFDeriv ℝ r (fun q:Phase=>
        (((fun j=>A' j q),b' q)-((fun j=>A j p₀),0):Coeffs)) p‖≤M := by
  classical
  let S:Submodule ℝ Coeffs:={
    carrier:={c|∀j,(c.1 j).toLinearMap.IsSymmetric}
    zero_mem':=fun _=>LinearMap.IsSymmetric.zero
    add_mem':=fun hc hd j=>(hc j).add (hd j)
    smul_mem':=fun z c hc j=>LinearMap.IsSymmetric.smul (c:=z) (by simp) (hc j) }
  let f:=fun p:Phase=>((fun j=>A j p),b p)
  let back:Coeffs:=((fun j=>A j p₀),0)
  have sf:ContDiffOn ℝ ∞ f O:=(contDiffOn_pi.2 sa).prodMk sb
  obtain ⟨U,K,g,uo,ip,sub,ck,ks,sg,eq,off,pres,bd⟩:=
    localize_constrained_coefficient openO inO sf S back (sym _ inO) sym
  refine ⟨U,K,fun j p=>(g p).1 j,fun p=>(g p).2,uo,ip,sub,ck,ks,
    contDiff_pi.1 (contDiff_fst.comp sg),contDiff_snd.comp sg,?_,?_,pres,bd⟩
  · intro p hp
    have ep:=eq hp
    exact ⟨fun j=>congrArg (fun q:Coeffs=>q.1 j) ep,congrArg Prod.snd ep⟩
  · intro p hp
    have ep:=off p hp
    exact ⟨fun j=>congrArg (fun q:Coeffs=>q.1 j) ep,congrArg Prod.snd ep⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
