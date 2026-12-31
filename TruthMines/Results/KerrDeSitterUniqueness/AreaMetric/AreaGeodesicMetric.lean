module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactAreaDistance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Genuine geodesic parametrization in the compact collapsed length space

The distance may have a nontrivial zero-distance relation (each axis is
collapsed to a tip). Tychonoff's theorem constructs an isometric
parametrization in this pseudometric without assuming that each limiting
representative is continuous in the original rectangle coordinates. -/
@[expose] public noncomputable section
open Set
open scoped ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem compact_interpolation {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (d : V→V→ℝ) (_h0 : ∀ x y, 0≤d x y)
    (sym : ∀ x y, d x y=d y x) (tri : ∀ x y z, d x z≤d x y+d y z)
    (self : ∀ x, d x x=0)
    (continuousD : Continuous (fun xy:V×V=>d xy.1 xy.2))
    (split : ∀ (p q : V) (s:ℝ), 0≤s → s≤d p q →
        ∃ z, d p z=s ∧ d z q=d p q-s)
    (p q : V) :
    ∃ γ : Icc (0:ℝ) (d p q)→V,
      (∀ t, d p (γ t)=t.val ∧ d (γ t) q=d p q-t.val) ∧
      ∀ s t, d (γ s) (γ t)=|s.val-t.val| := by
  classical
  let r:=d p q
  let T:=Icc (0:ℝ) r
  have finite (S : Finset T) :
      ∃ γ:T→V, (∀ t∈S, d p (γ t)=t.val ∧ d (γ t) q=r-t.val) ∧
      ∀ s∈S, ∀ t∈S, d (γ s) (γ t)=|s.val-t.val| := by
    induction S using Finset.induction_on_max with
    | empty => exact ⟨fun _=>p,by simp,by simp⟩
    | @insert a S ord ih =>
      obtain ⟨γ,H,J⟩:=ih
      have notin:a∉S := fun h=>lt_irrefl a (ord a h)
      obtain ⟨z,hz₁,hz₂,hz₃⟩ : ∃ z, d p z=a.val ∧ d z q=r-a.val ∧
          ∀ t∈S, d (γ t) z=a.val-t.val := by
        by_cases hS:S.Nonempty
        · let b:=S.max' hS
          have hb:b∈S := S.max'_mem hS
          have ba:b.val<a.val := ord b hb
          obtain ⟨z,hz,hq⟩:=split (γ b) q (a.val-b.val) (by linarith)
            (by rw [(H b hb).2];exact sub_le_sub_right a.property.2 _)
          have hqr:d z q=r-a.val := by rw [hq,(H b hb).2];ring
          have up:d p z≤a.val := by linarith only [tri p (γ b) z,(H b hb).1,hz]
          have down:a.val≤d p z := by linarith only [tri p z q,hqr]
          refine ⟨z,le_antisymm up down,hqr,fun t ht=>?_⟩
          have tb:t.val≤b.val := S.le_max' t ht
          have u:d (γ t) z≤a.val-t.val := by
            have u:=tri (γ t) (γ b) z
            rw [J t ht b hb,abs_of_nonpos (sub_nonpos.mpr tb),hz] at u
            linarith
          have l:a.val-t.val≤d (γ t) z := by
            linarith only [tri (γ t) z q,(H t ht).2,hqr]
          exact le_antisymm u l
        · obtain ⟨z,hz,hq⟩:=split p q a.val a.property.1 a.property.2
          exact ⟨z,hz,hq,fun t ht=>False.elim (hS ⟨t,ht⟩)⟩
      let γ':T→V:=fun t=>if t=a then z else γ t
      have old (t : T) (ht : t∈S) : γ' t=γ t := by
        have ne:t≠a := (ord t ht).ne
        simp [γ',ne]
      have fresh:γ' a=z := by simp [γ']
      refine ⟨γ',?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with e|ht
        · subst t;rw [fresh];exact ⟨hz₁,hz₂⟩
        · rw [old t ht];exact H t ht
      · intro s hs t ht
        rcases Finset.mem_insert.mp hs with e|hs <;> rcases Finset.mem_insert.mp ht with e'|ht
        · subst s;subst t;rw [self,sub_self,abs_zero]
        · subst s;rw [fresh,old t ht,sym z (γ t),hz₃ t ht,abs_of_nonneg (sub_nonneg.mpr (show t.val≤a.val from (ord t ht).le))]
        · subst t;rw [fresh,old s hs,hz₃ s hs,abs_of_nonpos (sub_nonpos.mpr (show s.val≤a.val from (ord s hs).le))];ring
        · rw [old s hs,old t ht];exact J s hs t ht
  let K (st:T×T) : Set (T→V) :=
    {γ | (d p (γ st.1)=st.1.val ∧ d (γ st.1) q=r-st.1.val) ∧
      (d p (γ st.2)=st.2.val ∧ d (γ st.2) q=r-st.2.val) ∧
      d (γ st.1) (γ st.2)=|st.1.val-st.2.val|}
  have CD (u v : T) : Continuous (fun γ:T→V=>d (γ u) (γ v)) := by
    let A : (T→V)→V := fun γ=>γ u
    let B : (T→V)→V := fun γ=>γ v
    have cA:Continuous A := continuous_apply u
    have cB:Continuous B := continuous_apply v
    exact continuousD.comp (cA.prodMk cB)
  have CP (u : T) : Continuous (fun γ:T→V=>d p (γ u)) := by
    have cA : Continuous (fun γ:T→V=>γ u) := continuous_apply u
    exact continuousD.comp (continuous_const.prodMk cA)
  have CQ (u : T) : Continuous (fun γ:T→V=>d (γ u) q) := by
    have cA : Continuous (fun γ:T→V=>γ u) := continuous_apply u
    exact continuousD.comp (cA.prodMk continuous_const)
  have closed (st : T×T) : IsClosed (K st) := by
    change IsClosed (({γ : T→V | d p (γ st.1)=st.1.val} ∩
      {γ : T→V | d (γ st.1) q=r-st.1.val}) ∩
      (({γ : T→V | d p (γ st.2)=st.2.val} ∩
      {γ : T→V | d (γ st.2) q=r-st.2.val}) ∩
      {γ : T→V | d (γ st.1) (γ st.2)=|st.1.val-st.2.val|}))
    exact ((isClosed_eq (CP _) continuous_const).inter (isClosed_eq (CQ _) continuous_const)).inter
      (((isClosed_eq (CP _) continuous_const).inter (isClosed_eq (CQ _) continuous_const)).inter
        (isClosed_eq (CD _ _) continuous_const))
  obtain ⟨γ,hγ⟩ := IsCompact.inter_iInter_nonempty (s:=(univ:Set (T→V))) isCompact_univ K closed (by
    intro S
    let U:=S.image Prod.fst ∪ S.image Prod.snd
    obtain ⟨γ,H,J⟩:=finite U
    refine ⟨γ,mem_univ _,mem_iInter.mpr fun st=>mem_iInter.mpr fun hs=>?_⟩
    have h1:st.1∈U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    have h2:st.2∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    exact ⟨H _ h1,H _ h2,J _ h1 _ h2⟩)
  have h (s t:T) : γ∈K (s,t) := mem_iInter.mp hγ.2 (s,t)
  exact ⟨γ,fun t=>(h t t).1,fun s t=>(h s t).2.2⟩

/-- The closed domain with its intrinsic collapsed area length has
distance-realizing paths. The map is an isometry in the length
pseudometric, not in the original Euclidean coordinates. -/
theorem exists_area_geodesic {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (p q : D) :
    ∃ γ : Icc (0:ℝ) (finiteAreaDistance μ F D p.val q.val)→D,
      (∀ t, finiteAreaDistance μ F D p.val (γ t).val=t.val ∧
        finiteAreaDistance μ F D (γ t).val q.val=finiteAreaDistance μ F D p.val q.val-t.val) ∧
      ∀ s t, finiteAreaDistance μ F D (γ s).val (γ t).val=|s.val-t.val| := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hK
  let d: D→D→ℝ := fun x y=>finiteAreaDistance μ F D x.val y.val
  obtain ⟨C,hB⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have N (x y : D) : areaDistance μ F D x.val y.val≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB x.val x.property y.val y.property)
  have h0 (x y : D) : 0≤d x y := ENNReal.toReal_nonneg
  have symmetry (x y : D) : d x y=d y x := by
    unfold d finiteAreaDistance
    rw [areaDistance_symm μ F D x.val y.val]
  have tri (x y z : D) : d x z≤d x y+d y z := by
    unfold d finiteAreaDistance
    have T:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨N x y,N y z⟩)
      (areaDistance_triangle μ F D x.val y.val z.val)
    rwa [ENNReal.toReal_add (N x y) (N y z)] at T
  have self (x : D) : d x x=0 := by unfold d finiteAreaDistance;rw [areaDistance_self x.property];rfl
  have bd (x y : D) : d x y≤(C:ℝ)*dist x y := by
    unfold d finiteAreaDistance
    change _ ≤ (C:ℝ)*dist x.val y.val
    rw [←ENNReal.toReal_ofReal (show 0≤(C:ℝ)*dist x.val y.val by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB x.val x.property y.val y.property)
  have lips : LipschitzWith (2*C) (fun xy:D×D=>d xy.1 xy.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have B1 : d x.1 y.1≤(C:ℝ)*dist x y := (bd x.1 y.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left (dist x.1 y.1) (dist x.2 y.2)) C.2)
    have B2 : d x.2 y.2≤(C:ℝ)*dist x y := (bd x.2 y.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right (dist x.1 y.1) (dist x.2 y.2)) C.2)
    change d x.1 y.1≤(C:ℝ)*dist x y at B1
    change d x.2 y.2≤(C:ℝ)*dist x y at B2
    rw [Real.dist_eq,NNReal.coe_mul]
    norm_num
    apply abs_le.mpr
    have U := tri x.1 y.1 x.2;have V:=tri y.1 y.2 x.2
    rw [symmetry y.2 x.2] at V
    have L := tri y.1 x.1 y.2;have W:=tri x.1 x.2 y.2
    rw [symmetry y.1 x.1] at L
    exact ⟨by linarith,by linarith⟩
  have split (p q : D) (s : ℝ) (h : 0≤s) (h' : s≤d p q) :
      ∃ z : D, d p z=s ∧ d z q=d p q-s := by
    obtain ⟨z,hz,A,B⟩:=exact_distance_split hD hK hF p.property q.property h h'
    exact ⟨⟨z,hz⟩,A,B⟩
  exact compact_interpolation d h0 symmetry tri self lips.continuous split p q

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
