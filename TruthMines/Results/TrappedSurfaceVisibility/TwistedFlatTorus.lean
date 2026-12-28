module

public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatCausality
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Atlas

/-!
# The true two-dimensional sharpness source and incoming torus

Use the same square lattice torus for the source and the incoming cut.
The source wraps the shorter central torus with coordinate y divided by
two; the incoming sheet has the full transverse period. The deck
equivariance makes both maps genuine smooth maps on the quotient,
rather than a three-dimensional generator base or a disconnected sheet.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Hodge

namespace TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "coverProj" => TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat.π

/-- The full standard rank-two integer lattice in the actual surface model. -/
def torusLattice : Submodule ℤ V₂ := Submodule.span ℤ (range axes2)

instance : DiscreteTopology torusLattice :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range axes2)))

instance : IsZLattice ℝ torusLattice :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (range axes2)))

/-- A single connected, compact torus of dimension two. -/
abbrev Torus := ComplexTorus torusLattice

instance : ChartedSpace V₂ Torus := torusChartedSpace torusLattice
instance : IsManifold I₂ ∞ Torus := torus_isRealManifold torusLattice
instance : CompactSpace Torus := torus_compact torusLattice
instance : DiscreteTopology torusLattice.toAddSubgroup := inferInstanceAs (DiscreteTopology torusLattice)
instance : IsClosed (torusLattice.toAddSubgroup : Set V₂) := AddSubgroup.isClosed_of_discreteTopology
instance : T2Space Torus := inferInstanceAs (T2Space (V₂ ⧸ torusLattice.toAddSubgroup))
instance : MeasurableSpace Torus := borel _
instance : BorelSpace Torus := ⟨rfl⟩

/-- Actual covering projection for the two-dimensional lattice torus. -/
def torusProj : V₂ → Torus := QuotientAddGroup.mk

theorem torusProj_smooth : ContMDiff I₂ I₂ ∞ torusProj :=
  torus_projection_smooth torusLattice

theorem torusProj_mfderiv (p : V₂) :
    mfderiv I₂ I₂ torusProj p = ContinuousLinearMap.id ℝ V₂ :=
  torus_mfderiv_projection torusLattice p

theorem torus_chart_inverse (q : Torus) :
    ((chartAt V₂ q).symm : V₂ → Torus) = torusProj :=
  torus_chartAt_symm torusLattice q

instance : SecondCountableTopology Torus :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    (QuotientAddGroup.isOpenQuotientMap_mk (N:=torusLattice.toAddSubgroup))

instance : MeasurableSpace Spacetime := borel _
instance : BorelSpace Spacetime := ⟨rfl⟩
instance : SecondCountableTopology Spacetime :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    (show IsOpenQuotientMap coverProj from MulAction.isOpenQuotientMap_quotientMk)

private theorem axes_repr (v : V₂) (i : Fin 2) : axes2.repr v i = v i := by
  rfl

private theorem lattice_mem_iff (v : V₂) :
    v ∈ torusLattice ↔ ∀ i : Fin 2, ∃ n : ℤ, (n : ℝ) = v i := by
  unfold torusLattice
  rw [axes2.mem_span_iff_repr_mem ℤ]
  simp only [axes_repr,Set.mem_range]
  rfl

private theorem coords_of_torus_eq {x y : V₂} (h : torusProj x=torusProj y) :
    ∃ m n : ℤ, x 0-y 0=m ∧ x 1-y 1=n := by
  have hmem : x-y ∈ torusLattice :=
    (QuotientAddGroup.eq_iff_sub_mem).1 h
  obtain ⟨m,hm⟩ := (lattice_mem_iff _).1 hmem 0
  obtain ⟨n,hn⟩ := (lattice_mem_iff _).1 hmem 1
  exact ⟨m,n,hm.symm,hn.symm⟩

private theorem torus_eq_of_coords {x y : V₂} {m n : ℤ}
    (hm : x 0-y 0=m) (hn : x 1-y 1=n) : torusProj x=torusProj y := by
  apply QuotientAddGroup.eq_iff_sub_mem.2
  apply (lattice_mem_iff _).2
  intro i; fin_cases i
  · exact ⟨m,hm.symm⟩
  · exact ⟨n,hn.symm⟩

/-- Covering-space source parametrization; the first spatial tangent has
half the length of the corresponding incoming-cut tangent. -/
def sourceRaw (y : V₂) : V₄ := WithLp.toLp 2 ![0,0,y 0/2,y 1]

/-- Covering-space incoming congruence, with unit initial normal distance. -/
def incomingRaw (y : V₂) (t : ℝ) : V₄ :=
  WithLp.toLp 2 ![t,1-t,y 0,y 1]

@[simp] theorem sourceRaw_t (y : V₂) : sourceRaw y 0=0 := rfl
@[simp] theorem sourceRaw_x (y : V₂) : sourceRaw y 1=0 := rfl
@[simp] theorem sourceRaw_y (y : V₂) : sourceRaw y 2=y 0/2 := rfl
@[simp] theorem sourceRaw_z (y : V₂) : sourceRaw y 3=y 1 := rfl
@[simp] theorem incomingRaw_t (y : V₂) (t : ℝ) : incomingRaw y t 0=t := rfl
@[simp] theorem incomingRaw_x (y : V₂) (t : ℝ) : incomingRaw y t 1=1-t := rfl
@[simp] theorem incomingRaw_y (y : V₂) (t : ℝ) : incomingRaw y t 2=y 0 := rfl
@[simp] theorem incomingRaw_z (y : V₂) (t : ℝ) : incomingRaw y t 3=y 1 := rfl

theorem sourceRaw_periodic {y z : V₂} (h : torusProj y=torusProj z) :
    coverProj (sourceRaw y) = coverProj (sourceRaw z) := by
  obtain ⟨m,n,hm,hn⟩ := coords_of_torus_eq h
  let g : Deck := Multiplicative.ofAdd (m,n)
  apply π_eq_iff.2
  refine ⟨g,?_⟩
  have hg : index g = (m,n) := rfl
  ext i; fin_cases i <;> simp [hg,sourceRaw] <;> linarith

theorem incomingRaw_periodic {y z : V₂} (t : ℝ) (h : torusProj y=torusProj z) :
    coverProj (incomingRaw y t) = coverProj (incomingRaw z t) := by
  obtain ⟨m,n,hm,hn⟩ := coords_of_torus_eq h
  let g : Deck := Multiplicative.ofAdd (2*m,n)
  apply π_eq_iff.2
  refine ⟨g,?_⟩
  have hg : index g = (2*m,n) := rfl
  have hs : deckSign g = 1 := by
    unfold deckSign
    rw [hg]
    exact Even.neg_one_zpow ⟨m,by ring⟩
  ext i; fin_cases i <;> simp [hg,hs,incomingRaw] <;> linarith

/-- The central torus in the quotient spacetime. -/
def source : Torus → Spacetime :=
  Quotient.lift (fun y => coverProj (sourceRaw y))
    (fun _ _ h => sourceRaw_periodic (Quotient.sound h))

/-- The incoming congruence on the full transverse torus. -/
def incoming (p : Torus × ℝ) : Spacetime :=
  Quotient.lift (fun y => coverProj (incomingRaw y p.2))
    (fun _ _ h => incomingRaw_periodic p.2 (Quotient.sound h)) p.1

@[simp] theorem source_proj (y : V₂) : source (torusProj y)=coverProj (sourceRaw y) := rfl
@[simp] theorem incoming_proj (y : V₂) (t : ℝ) :
    incoming (torusProj y,t)=coverProj (incomingRaw y t) := rfl

private def axis2 (i : Fin 2) : V₂ →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Exact derivative of the source lift in the cover. -/
def sourceLinear : V₂ →L[ℝ] V₄ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![0,0,(1/2:ℝ) • (EuclideanSpace.proj (0:Fin 2)),EuclideanSpace.proj 1])

theorem sourceLinear_eq (y : V₂) : sourceLinear y=sourceRaw y := by
  ext i; fin_cases i <;> simp [sourceLinear,sourceRaw] <;> ring

/-- Exact derivative of a transverse incoming cut in the cover. -/
def incomingLinear : V₂ →L[ℝ] V₄ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![0,0,EuclideanSpace.proj (0:Fin 2),EuclideanSpace.proj 1])

theorem incomingLinear_eval (v : V₂) :
    incomingLinear v = WithLp.toLp 2 ![0,0,v 0,v 1] := by
  ext i; fin_cases i <;> simp [incomingLinear]

theorem incomingRaw_affine (y : V₂) (t : ℝ) :
    incomingRaw y t = incomingLinear y + incomingRaw 0 t := by
  ext i; fin_cases i <;> simp [incomingLinear_eval,incomingRaw]

theorem sourceRaw_contDiff : ContDiff ℝ ∞ sourceRaw := by
  rw [← show ⇑sourceLinear = sourceRaw from funext sourceLinear_eq]
  exact sourceLinear.contDiff

theorem incomingRaw_contDiff : ContDiff ℝ ∞ (fun p : V₂ × ℝ => incomingRaw p.1 p.2) := by
  unfold incomingRaw
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.2
  intro i; fin_cases i
  · exact contDiff_snd
  · exact contDiff_const.sub contDiff_snd
  · exact (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp contDiff_fst

theorem source_smooth : ContMDiff I₂ I₄ ∞ source := by
  intro p
  let e := chartAt V₂ p
  have hlocal : source =ᶠ[𝓝 p] fun q => coverProj (sourceRaw (e q)) := by
    filter_upwards [e.open_source.mem_nhds (mem_chart_source V₂ p)] with q hq
    have h : torusProj (e q)=q := by
      rw [← congrFun (torus_chart_inverse p) (e q)]
      exact e.left_inv hq
    exact (congrArg source h.symm).trans (source_proj (e q))
  have hE : ContMDiffAt I₂ I₂ ∞ e p := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
    (mem_chart_source V₂ p)
  exact ContMDiffAt.congr_of_eventuallyEq
    (projection_smooth.contMDiffAt.comp p (sourceRaw_contDiff.contMDiff.contMDiffAt.comp p hE)) hlocal

theorem incoming_smooth : ContMDiff (ModelWithCorners.prod I₂ 𝓘(ℝ,ℝ)) I₄ ∞ incoming := by
  intro p
  let e := chartAt V₂ p.1
  have hlocal : incoming =ᶠ[𝓝 p] fun q => coverProj (incomingRaw (e q.1) q.2) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (e.open_source.mem_nhds (mem_chart_source V₂ p.1))] with q hq
    have h : torusProj (e q.1)=q.1 := by
      rw [← congrFun (torus_chart_inverse p.1) (e q.1)]
      exact e.left_inv hq
    have heq : q = (torusProj (e q.1),q.2) := Prod.ext h.symm rfl
    exact (congrArg incoming heq).trans (incoming_proj (e q.1) q.2)
  have he : ContMDiffAt I₂ I₂ ∞ e p.1 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p.1) (mem_chart_source V₂ p.1)
  let K : V₄ := WithLp.toLp 2 ![1,-1,0,0]
  let X : V₄ := WithLp.toLp 2 ![0,1,0,0]
  let Iprod := ModelWithCorners.prod I₂ 𝓘(ℝ,ℝ)
  have hlin : ContMDiffAt Iprod I₄ ∞ (fun q : Torus × ℝ => incomingLinear (e q.1)) p :=
    incomingLinear.contDiff.contMDiff.contMDiffAt.comp p (he.comp p contMDiffAt_fst)
  have htime : ContMDiffAt Iprod 𝓘(ℝ,ℝ) ∞ (Prod.snd : Torus × ℝ → ℝ) p :=
    contMDiffAt_snd
  have hraw : ContMDiffAt Iprod I₄ ∞
      (fun q : Torus × ℝ => incomingRaw (e q.1) q.2) p := by
    have hX : ContMDiffAt Iprod I₄ ∞ (fun _ : Torus × ℝ => X) p := contMDiffAt_const
    have hK : ContMDiffAt Iprod I₄ ∞ (fun _ : Torus × ℝ => K) p := contMDiffAt_const
    have hsum := hlin.add (hX.add (htime.smul hK))
    have hEq : (fun q : Torus × ℝ => incomingLinear (e q.1)+ (X+q.2 • K)) =
        (fun q => incomingRaw (e q.1) q.2) := by
      funext q
      ext i; fin_cases i <;> simp [incomingLinear_eval,incomingRaw,K,X] <;> ring
    rw [← hEq]
    exact hsum
  have hs : ContMDiffAt Iprod I₄ ∞
      (fun q : Torus × ℝ => coverProj (incomingRaw (e q.1) q.2)) p :=
    projection_smooth.contMDiffAt.comp p hraw
  exact hs.congr_of_eventuallyEq hlocal

theorem source_injective : Function.Injective source := by
  intro s t h
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective t
  change source (torusProj y) = source (torusProj z) at h
  rw [source_proj,source_proj] at h
  have he := π_eq_iff.1 h
  obtain ⟨g,hg⟩ := he
  apply torus_eq_of_coords (m := (index g).1) (n := (index g).2)
  · have hs := congrArg (fun v : V₄ => v 2) hg
    simp at hs
    linarith
  · have hs := congrArg (fun v : V₄ => v 3) hg
    simp at hs
    linarith

theorem incoming_injOn : InjOn incoming {p : Torus × ℝ | p.2 < 1} := by
  rintro ⟨s,a⟩ hs ⟨t,b⟩ ht h
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective t
  change incoming (torusProj y,a) = incoming (torusProj z,b) at h
  rw [incoming_proj,incoming_proj] at h
  obtain ⟨g,hg⟩ := π_eq_iff.1 h
  have hab : a=b := by
    simpa using (congrArg (fun v : V₄ => v 0) hg).symm
  subst b
  have hsx := congrArg (fun v : V₄ => v 1) hg
  simp only [act_x,incomingRaw_x] at hsx
  change a < 1 at hs
  have hp : 0 < 1-a := by linarith
  have hsign : deckSign g=1 := by nlinarith
  have hev : Even (index g).1 := by
    unfold deckSign at hsign
    rw [neg_one_zpow_eq_ite] at hsign
    split_ifs at hsign with hh
    · exact hh
    · norm_num at hsign
  obtain ⟨m,hm⟩ := hev
  have hy := congrArg (fun v : V₄ => v 2) hg
  have hz := congrArg (fun v : V₄ => v 3) hg
  simp only [act_y,act_z,incomingRaw_y,incomingRaw_z] at hy hz
  have he : torusProj y=torusProj z := torus_eq_of_coords (m:=m) (n:=(index g).2)
    (by rw [hm] at hy; push_cast at hy; linarith) (by linarith)
  exact Prod.ext he rfl

end TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat
