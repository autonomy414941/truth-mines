module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.TensorComponents
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.BoundaryLift

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R]

private theorem projection_d_general (K L : Cpx R) (i₀ i j₀ j n n' : ℤ)
    (hi : i₀+1=i) (hj : j₀+1=j) (hn : n+1=n') (h : i+j=n') :
    (tensor K L).d n n' ≫ componentProjection K L i j n' h =
      componentProjection K L i₀ j n (by omega) ≫ (K.d i₀ i ▷ L.X j) +
      ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (i,j₀) •
        (componentProjection K L i j₀ n (by omega) ≫ (K.X i ◁ L.d j₀ j)) := by
  subst n'
  exact componentProjection_d K L i₀ i j₀ j n hi hj h

private theorem boundary_top (K L : Cpx R) (k j n : ℤ) (h : k+j=n) :
    inclusion K L (k-1) j (n-1) (by omega) ≫ (tensor K L).d (n-1) n ≫
      componentProjection K L k j n h = K.d (k-1) k ▷ L.X j := by
  rw [projection_d_general K L (k-1) k (j-1) j (n-1) n (by omega) (by omega)
    (by omega) h]
  simp [Preadditive.comp_add, Linear.comp_units_smul, inclusion_componentProjection_other_assoc,
    show k-1 ≠ k by omega]

private theorem boundary_above_zero (K L : Cpx R) (k j i q n : ℤ)
    (h : k+j=n) (hq : i+q=n) (hi : k < i) :
    inclusion K L (k-1) j (n-1) (by omega) ≫ (tensor K L).d (n-1) n ≫
      componentProjection K L i q n hq = 0 := by
  rw [projection_d_general K L (i-1) i (q-1) q (n-1) n (by omega) (by omega)
    (by omega) hq]
  simp [Preadditive.comp_add, Linear.comp_units_smul, inclusion_componentProjection_other_assoc,
    show k-1 ≠ i-1 by omega, show k-1 ≠ i by omega]

/-- Support of a genuine cycle in the finitely many bidegrees whose
first cochain index is at most p. -/
def cycleSupported (K L : Cpx R) (n p : ℤ) (z : (tensor K L).cycles n) : Prop :=
  ∀ i j (h : i+j=n), p < i →
    (componentProjection K L i j n h).hom (((tensor K L).iCycles n).hom z) = 0

/-- A homology class represented by such a cycle. The representative
is an actual cycle and not an arbitrary graded vector. -/
def homologySupported (K L : Cpx R) (n p : ℤ)
    (w : (tensor K L).homology n) : Prop :=
  ∃ z : (tensor K L).cycles n, ((tensor K L).homologyπ n).hom z = w ∧
    cycleSupported K L n p z

/-- The top bidegree component of a supported cycle is a cycle for the
first-factor differential. -/
theorem top_component_cycle (K L : Cpx R) (k j n : ℤ) (h : k+j=n)
    (z : (tensor K L).cycles n) (hz : cycleSupported K L n k z) :
    (K.d k (k+1) ▷ L.X j).hom
      ((componentProjection K L k j n h).hom (((tensor K L).iCycles n).hom z)) = 0 := by
  let T := tensor K L
  have hd := congrArg (fun f : T.cycles n ⟶ T.X (n+1) => f.hom z) (T.iCycles_d n (n+1))
  change (T.d n (n+1)).hom ((T.iCycles n).hom z) = 0 at hd
  have he := congrArg (fun f : T.X n ⟶ K.X (k+1) ⊗ L.X j =>
    f.hom ((T.iCycles n).hom z))
    (projection_d_general K L k (k+1) (j-1) j n (n+1) rfl (by omega) rfl (by omega))
  change (componentProjection K L (k+1) j (n+1) (by omega)).hom
      ((T.d n (n+1)).hom ((T.iCycles n).hom z)) = _ at he
  rw [hd, map_zero] at he
  have hz' := hz (k+1) (j-1) (by omega) (by omega)
  change (componentProjection K L (k+1) (j-1) n (by omega)).hom ((T.iCycles n).hom z) = 0 at hz'
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply, hz', map_zero,
    smul_zero, add_zero] at he
  exact he.symm

/-- A coefficient map that kills the top homology layer carries
supported classes into the next lower support. The correction is an
actual total boundary lifted along the first differential. No
multiplicative structure on a truncated Koszul complex is needed. -/
theorem homologySupported_drop (K L L' : Cpx R) (f : L ⟶ L') (n k : ℤ)
    (hflat : ∀ j, Module.Flat R (L.X j)) (hflat' : ∀ j, Module.Flat R (L'.X j))
    (hzero : K.homology k ◁ f.f (n-k)=0)
    (w : (tensor K L).homology n) (hw : homologySupported K L n k w) :
    homologySupported K L' n (k-1) ((homologyMap (map (𝟙 K) f) n).hom w) := by
  let T := tensor K L
  let T' := tensor K L'
  let F : T ⟶ T' := map (𝟙 K) f
  obtain ⟨z, hclass, hz⟩ := hw
  let j := n-k
  let x := (componentProjection K L k j n (by dsimp [j]; omega)).hom ((T.iCycles n).hom z)
  have hx : (K.d k (k+1) ▷ L.X j).hom x = 0 :=
    top_component_cycle K L k j n (by dsimp [j]; omega) z hz
  letI := hflat j
  letI := hflat' j
  obtain ⟨b, hb⟩ := lift_mapped_boundary K k (L.X j) (L'.X j) (f.f j) hzero x hx
  let u : T'.X (n-1) := (inclusion K L' (k-1) j (n-1) (by dsimp [j]; omega)).hom b
  let y : T'.cycles n := (cyclesMap F n).hom z
  let v : T'.cycles n := (T'.toCycles (n-1) n).hom u
  have hy := congrArg (fun g : T.cycles n ⟶ T'.X n => g.hom z) (cyclesMap_i F n)
  change (T'.iCycles n).hom y = (F.f n).hom ((T.iCycles n).hom z) at hy
  have hproj (i q : ℤ) (hq : i+q=n) :
      (componentProjection K L' i q n hq).hom ((T'.iCycles n).hom y) =
        (K.X i ◁ f.f q).hom
          ((componentProjection K L i q n hq).hom ((T.iCycles n).hom z)) := by
    rw [hy]
    exact congrArg (fun g : T.X n ⟶ K.X i ⊗ L'.X q =>
      g.hom ((T.iCycles n).hom z)) (componentProjection_map K L L' f i q n hq)
  have hv := congrArg (fun g : T'.X (n-1) ⟶ T'.X n => g.hom u) (T'.toCycles_i (n-1) n)
  change (T'.iCycles n).hom v = (T'.d (n-1) n).hom u at hv
  refine ⟨y-v, ?_, ?_⟩
  · rw [map_sub]
    have hv' := congrArg (fun g : T'.X (n-1) ⟶ T'.homology n => g.hom u)
      (T'.toCycles_comp_homologyπ (n-1) n)
    change (T'.homologyπ n).hom v = 0 at hv'
    rw [hv', sub_zero, ← hclass]
    exact (congrArg (fun g : T.cycles n ⟶ T'.homology n => g.hom z)
      (homologyπ_naturality F n)).symm
  · intro i q hq hi
    rw [map_sub, map_sub, hproj i q hq, hv]
    by_cases hik : i=k
    · subst i
      have hqj : q=j := by dsimp [j]; omega
      subst q
      have he := congrArg (fun g : K.X (k-1) ⊗ L'.X j ⟶ K.X k ⊗ L'.X j => g.hom b)
        (boundary_top K L' k j n (by dsimp [j]; omega))
      change (componentProjection K L' k j n hq).hom ((T'.d (n-1) n).hom u) =
        (K.d (k-1) k ▷ L'.X j).hom b at he
      rw [he, hb]
      exact sub_self _
    · have hi' : k < i := by omega
      rw [hz i q hq hi', map_zero]
      have he := congrArg (fun g : K.X (k-1) ⊗ L'.X j ⟶ K.X i ⊗ L'.X q => g.hom b)
        (boundary_above_zero K L' k j i q n (by dsimp [j]; omega) hq hi')
      change (componentProjection K L' i q n hq).hom ((T'.d (n-1) n).hom u) = 0 at he
      rw [he, sub_zero]

end TruthMines.Core.RingTheory.LocalHomological.Codepth
