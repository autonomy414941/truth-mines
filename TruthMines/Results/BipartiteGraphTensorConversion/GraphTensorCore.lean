module

public import TruthMines.Results.BipartiteGraphTensorConversion.GraphPorts
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Coordinates
import TruthMines.Core.NumberTheory.Transcendence.TensorRate.StrictComparison
import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Restriction

/-! The genuine Cartesian graph tensors and their powers as the existing
spectral objects. Local restriction is transported back to the exact
coefficientwise meaning of `Restricts` in Statement. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BipartiteGraphTensorConversion

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor
open scoped Classical BigOperators

/-- Native Core object with one given Cartesian alphabet per party. -/
def tensorObject {K V : Type} [Field K] [Fintype V] {A : V → Type}
    [∀ w, Fintype (A w)] (T : (∀ w, A w) → K) : Obj K V :=
  (Raw.of (cart A) T).obj

theorem tensorObject_power {K V : Type} [Field K] [Fintype V] {A : V → Type}
    [∀ w, Fintype (A w)] (T : (∀ w, A w) → K) (N : ℕ) :
    tensorObject (kroneckerPower T N) = (tensorObject T)^N := by
  unfold tensorObject
  rw [← Raw.power_obj,Raw.obj_eq]
  let e : (∀ w, Fin N → A w) ≃ (Fin N → ∀ w, A w) :=
    ⟨fun x n w => x w n,fun x w n => x n w,fun _ => rfl,fun _ => rfl⟩
  refine .inl ⟨e,?_,fun _ => rfl⟩
  intro s x y h n i hi
  exact congrFun (h i hi) n

/-- Extract the actual coefficient matrices from the native layout restriction. -/
theorem restricts_of_tensorObject {K V : Type} [Field K] [Fintype V] [Nonempty V]
    {A B : V → Type} [∀ w,Fintype (A w)] [∀ w,Fintype (B w)]
    [∀ w,Nonempty (A w)] [∀ w,Nonempty (B w)]
    {S : (∀ w,A w) → K} {T : (∀ w,B w) → K}
    (h : (tensorObject S).Res (tensorObject T)) : Restricts S T := by
  classical
  have h' : (cart A).Res S (cart B) T := Obj.res_obj.mp h
  obtain ⟨F,hF⟩ := (res_legMaps (cart A) (cart B) S T).mp h'
  let a₀ : ∀ w,A w := fun _ => Classical.choice inferInstance
  let b₀ : ∀ w,B w := fun _ => Classical.choice inferInstance
  let L (w : V) (b : B w) (a : A w) := F.entry w (Function.update a₀ w a,Function.update b₀ w b)
  refine ⟨L, fun b => ?_⟩
  have he (w : V) (a : ∀ w,A w) : F.entry w (a,b) = L w (b w) (a w) := by
    apply F.at_leg w
    constructor
    · intro i hi; subst i; simp
    · intro i hi; subst i; simp
  rw [hF]
  change (∑ a, S a * ∏ w, F.entry w (a,b)) = _
  simp_rw [he]

namespace PortMatching

variable {P : Party → Type} [∀ w,Fintype (P w)] (G : PortMatching P)

/-- The coordinate bijection used in the existing raw wire product. -/
def edgeCoordinates {A : Type} : (∀ w, P w → A) ≃ (G.Edge → A×A) where
  toFun a e := (read a (G.endpoint e false),read a (G.endpoint e true))
  invFun z w p := let x := G.endpointEquiv.symm ⟨w,p⟩
                   if x.2 then (z x.1).2 else (z x.1).1
  left_inv a := by
    funext w p
    generalize hx : G.endpointEquiv.symm ⟨w,p⟩ = x
    have he : G.endpoint x.1 x.2 = ⟨w,p⟩ := by
      change G.endpointEquiv x = _
      rw [← hx,Equiv.apply_symm_apply]
    rcases x with ⟨e,b⟩
    cases b
    · change read a (G.endpoint e false) = a w p
      rw [he]
    · change read a (G.endpoint e true) = a w p
      rw [he]
  right_inv z := by
    funext e
    apply Prod.ext
    · change (if (G.endpointEquiv.symm (G.endpointEquiv (e,false))).2 then
          (z (G.endpointEquiv.symm (G.endpointEquiv (e,false))).1).2 else
          (z (G.endpointEquiv.symm (G.endpointEquiv (e,false))).1).1) = (z e).1
      simp
    · change (if (G.endpointEquiv.symm (G.endpointEquiv (e,true))).2 then
          (z (G.endpointEquiv.symm (G.endpointEquiv (e,true))).1).2 else
          (z (G.endpointEquiv.symm (G.endpointEquiv (e,true))).1).1) = (z e).2
      simp

def object (K : Type) [Field K] (q : ℕ) [NeZero q] : Obj K Party :=
  tensorObject (G.tensor K q)

theorem object_eq_edges (K : Type) [Field K] (q : ℕ) [NeZero q] :
    G.object K q = ∏ e : G.Edge, (Raw.edge K (G.endpoint e false).1 (G.endpoint e true).1 (ZMod q)).obj := by
  classical
  unfold object tensorObject
  rw [← Raw.pi_obj, Raw.obj_eq]
  refine .inl ⟨G.edgeCoordinates,?_,?_⟩
  · intro s x y h e
    constructor
    · intro hs
      exact congrFun (h (G.endpoint e false).1 hs) (G.endpoint e false).2
    · intro hs
      exact congrFun (h (G.endpoint e true).1 hs) (G.endpoint e true).2
  · intro z
    change G.tensor K q z = ∏ e : G.Edge, wire (ZMod q) K (G.edgeCoordinates z e)
    simp [tensor,wire,edgeCoordinates,Finset.prod_boole,G.matching_iff_edges]

theorem object_ne (K : Type) [Field K] (q : ℕ) [NeZero q] : G.object K q ≠ 0 := by
  rw [G.object_eq_edges]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Raw.edge_ne _ _ _ _)

theorem object_base {K F : Type} [Field K] [Field F] (q : ℕ) [NeZero q] (f : K →+* F) :
    Obj.base f (G.object K q) = G.object F q := by
  simp only [G.object_eq_edges,map_prod,← Raw.base_obj,Raw.base_edge]

def edgeDistanceSum (d : Party → Party → ℝ) : ℝ :=
  ∑ e : G.Edge, d (G.endpoint e false).1 (G.endpoint e true).1

theorem twice_edgeDistanceSum (d : Party → Party → ℝ) (hs : ∀ i j, d i j = d j i) :
    2*G.edgeDistanceSum d = ∑ h : HalfEdge P, d h.1 (G.mate h).1 := by
  classical
  have h := Equiv.sum_comp G.endpointEquiv (fun h : HalfEdge P => d h.1 (G.mate h).1)
  change (∑ x : G.Edge × Bool, d (G.endpoint x.1 x.2).1
    (G.mate (G.endpoint x.1 x.2)).1) = _ at h
  rw [Fintype.sum_prod_type] at h
  simp_rw [G.mate_endpoint,Fintype.sum_bool,Bool.not_false,Bool.not_true] at h
  simp_rw [hs (G.endpoint _ true).1 (G.endpoint _ false).1, ← two_mul, ← Finset.mul_sum] at h
  exact h

theorem price_object {K : Type} [Field K] (q : ℕ) [NeZero q] (p : Price K Party) :
    p (G.object K q) = G.edgeDistanceSum p.d * bits (ZMod q) := by
  classical
  rw [G.object_eq_edges,p.prod Finset.univ _ (fun _ _ => Raw.edge_ne _ _ _ _)]
  simp_rw [p.edge, ← Finset.sum_mul,edgeDistanceSum]

end PortMatching

end TruthMines.Results.BipartiteGraphTensorConversion
