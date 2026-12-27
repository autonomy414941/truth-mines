module

public import TruthMines.Results.ErgoregionNullLifetime.ShortLog
public import TruthMines.Results.ErgoregionNullLifetime.Leaves

/-! An isolated transverse contact with the support belongs to every
dense subset invariant under all tangent geodesics. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}

variable {G : LorentzianMetric 𝓘(ℝ,E) M}
local notation "V" => TangentSpace I₀ p

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem opposite (G : LorentzianMetric I₀ M) {k : V} (nk : k ≠ 0)
    (null : G.form p k k = 0) (x y : V)
    (hx : G.form p x x < 0) (hy : G.form p y y < 0) (xy : 0 < G.form p x y) :
    G.form p k x * G.form p k y ≤ 0 := by
  let a := G.form p k x
  let b := G.form p k y
  by_contra! h
  have ab : 0 < a*b := h
  have e : G.form p k (b • x - a • y) = 0 := by
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm b a)
  have he := (tangent_cone G nk null _ e).1
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,G.symmetric p y x] at he
  linarith only [he, mul_pos ab xy,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hx.le,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hy.le]

/-- A transverse isolated point of a union of leaves belongs to one of
the actual leaves. No uniqueness of the normal at crossings is needed. -/
theorem dense_contact_union
    (cover : ∀ x ∈ S, ∃ (W : Field) (A : Set M), x ∈ A ∧ A ⊆ S ∧
      NullLeaf G.toPseudoRiemannianMetric D hs T W A)
    (hp : p ∈ closure S)
    (v : V) (vt : G.form p v v < 0)
    (isolated : ∀ᶠ t in 𝓝 (0 : ℝ),
      maximalGeodesic D hs (TotalSpace.mk' E p v) t ∈ closure S → t = 0) :
    p ∈ S := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  have init : γ 0 = p := congrArg (fun z : TM => z.1) (maximalGeodesic_initial D hs u)
  have op := geodesicTimeDomain_open D hs u
  have geo := (maximalGeodesic_spec D hs u).1
  obtain ⟨U,up,L,cont,pair,reach,rad⟩ := short_logs G.toPseudoRiemannianMetric D hs p
  have hγ : ContinuousAt γ 0 := (geo.1.contMDiffAt
    (op.mem_nhds (geodesicTimeDomain_zero D hs u))).continuousAt
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ geodesicTimeDomain D hs u ∧ γ t ∈ U ∧
      L p (γ t) = t • v ∧ (γ t ∈ closure S → t = 0) := by
    exact (op.eventually_mem (geodesicTimeDomain_zero D hs u)).and
      ((hγ.eventually (show ∀ᶠ x in 𝓝 (γ 0), x ∈ U from init.symm ▸ up)).and ((rad v).and isolated))
  obtain ⟨l,r,lr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨a,la,an⟩ := exists_between lr.1
  obtain ⟨b,bp,br⟩ := exists_between lr.2
  have ab := an.trans bp
  have good (t) (ht : t ∈ Icc a b) := sub (show t ∈ Ioo l r from
    ⟨la.trans_le ht.1,ht.2.trans_lt br⟩)
  obtain ⟨_,au,ea,_⟩ := good _ (left_mem_Icc.mpr ab.le)
  obtain ⟨_,bu,eb,_⟩ := good _ (right_mem_Icc.mpr ab.le)
  have negA : G.form p (L p (γ a)) (L p (γ a)) < 0 := by
    simp only [ea,map_smul,smul_apply,smul_eq_mul]
    exact mul_neg_of_neg_of_pos an (mul_pos_of_neg_of_neg an vt)
  have negB : G.form p (L p (γ b)) (L p (γ b)) < 0 := by
    simp only [eb,map_smul,smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg bp (mul_neg_of_pos_of_neg bp vt)
  have cross : 0 < G.form p (L p (γ a)) (L p (γ b)) := by
    simp only [ea,eb,map_smul,smul_apply,smul_eq_mul]
    exact mul_pos bp (mul_pos_of_neg_of_neg an vt)
  -- Transfer three strict signs, without transferring any normal field.
  have fr := mem_closure_iff_frequently.mp hp
  obtain ⟨q,hq,uq,na,nb,nab⟩ := (fr.and_eventually
    ((show ∀ᶠ x in 𝓝 p, x ∈ U from up).and
      (((pair _ au _ au).eventually (gt_mem_nhds negA)).and
      (((pair _ bu _ bu).eventually (gt_mem_nhds negB)).and
        ((pair _ au _ bu).eventually (lt_mem_nhds cross)))))).exists
  obtain ⟨N,A,here,subA,leaf⟩ := cover q hq
  have nk := (leaf q here).1
  let f := fun t => G.form q (N q) (L q (γ t))
  have cf : ContinuousOn f (Icc a b) := (G.form q (N q)).continuous.comp_continuousOn
    ((cont q uq).comp (geo.1.continuousOn.mono (fun t h => (good t h).1))
      (fun t h => (good t h).2.1))
  have sign : f a * f b ≤ 0 :=
    opposite G nk (leaf q here).2.1 _ _ na nb nab
  obtain ⟨s,st,ds⟩ : ∃ s ∈ Icc a b, f s = 0 := by
    rcases mul_nonpos_iff.mp sign with h|h
    · exact intermediate_value_Icc' ab.le cf ⟨h.2,h.1⟩
    · exact intermediate_value_Icc ab.le cf h
  obtain ⟨dt,hit⟩ := reach q uq (γ s) (good s st).2.1
  have mem : γ s ∈ S := subA (hit ▸ ((leaf q here).2.2.2.2 _ ds 1 dt).1)
  rwa [(good s st).2.2.2 (subset_closure mem),init] at mem

theorem dense_contact (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
    (hp : p ∈ closure S)
    (v : V) (vt : G.form p v v < 0)
    (isolated : ∀ᶠ t in 𝓝 (0 : ℝ),
      maximalGeodesic D hs (TotalSpace.mk' E p v) t ∈ closure S → t = 0) :
    p ∈ S :=
  dense_contact_union (fun _ h => ⟨N,S,h,Subset.rfl,leaf⟩) hp v vt isolated

end TruthMines.Results.ErgoregionNullLifetime
