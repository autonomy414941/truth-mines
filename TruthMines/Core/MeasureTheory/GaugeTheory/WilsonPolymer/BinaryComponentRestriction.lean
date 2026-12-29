module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryMatroidPartition

/-! # Restriction to genuine binary matroid components

The component subkernel on the original coordinates is isomorphic to
the parity kernel on the actual component's face set. Its own binary
stabilizer consists only of constant masks.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]

/-- Zero extension along an inclusion of actual face supports. -/
def extendFaceMask {A B : Finset (Plaquette4D L)} (u : B → F₂) : A → F₂ :=
  fun p => if hp : p.val ∈ B then u ⟨p.val,hp⟩ else 0

omit [∀ i : Fin 4,NeZero (L i)] in
theorem binaryFaceBoundary_extendFaceMask {A B : Finset (Plaquette4D L)}
    (hBA : B ⊆ A) (u : B → F₂) :
    binaryFaceBoundary A (extendFaceMask u) = binaryFaceBoundary B u := by
  classical
  funext e
  let f : B ↪ A := ⟨fun p => ⟨p.val,hBA p.property⟩,fun p q h => Subtype.ext (congrArg (fun x : A => x.val) h)⟩
  change (∑ p : A,if e ∈ univ.image (plaquetteEdge p.val) then extendFaceMask u p else 0) =
    ∑ p : B,if e ∈ univ.image (plaquetteEdge p.val) then u p else 0
  calc
    _ = ∑ p ∈ univ.map f,if e ∈ univ.image (plaquetteEdge p.val) then extendFaceMask u p else 0 := by
      symm
      apply sum_subset (subset_univ _)
      intro p _ hp
      have hn : p.val ∉ B := by
        intro hb
        exact hp (mem_map.mpr ⟨⟨p.val,hb⟩,mem_univ _,rfl⟩)
      simp [extendFaceMask,hn]
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro p _
      change (if e ∈ univ.image (plaquetteEdge p.val) then
        (if hp : p.val ∈ B then u ⟨p.val,hp⟩ else 0) else 0) = _
      rw [dite_eq_left p.property]

variable (A : Finset (Plaquette4D L)) (hA : (1 : A → F₂) ∈ binaryKernel A)
variable (c : MatroidComponents A hA)

omit [∀ i : Fin 4,NeZero (L i)] in
theorem matroidPart_mem_iff (p : A) :
    p.val ∈ matroidPart A hA c ↔ componentOf (binaryKernel A) hA p = c := by
  constructor
  · intro hp
    exact ((mem_matroidPart A hA).mp hp).choose_spec
  · intro hp
    exact (mem_matroidPart A hA).mpr ⟨p.property,hp⟩

omit [∀ i : Fin 4,NeZero (L i)] in
theorem extendPart_mem (u : binaryKernel (matroidPart A hA c)) :
    extendFaceMask (A:=A) u.val ∈ componentKernel (binaryKernel A) hA c := by
  refine (mem_componentKernel _ _).mpr ⟨?_,fun p hp => ?_⟩
  · exact LinearMap.mem_ker.mpr (binaryFaceBoundary_extendFaceMask
      (matroidPart_subset A hA c) u.val |>.trans (LinearMap.mem_ker.mp u.property))
  · simp [extendFaceMask,mt (matroidPart_mem_iff A hA c p).mp hp]

/-- The actual zero-extension equivalence with the native component
subkernel, including its inverse given by restriction. -/
def componentKernelEquivPart :
    binaryKernel (matroidPart A hA c) ≃ₗ[F₂] componentKernel (binaryKernel A) hA c where
  toFun u := ⟨extendFaceMask u.val,extendPart_mem A hA c u⟩
  invFun u := by
    let v : matroidPart A hA c → F₂ := fun p => u.val ⟨p.val,matroidPart_subset A hA c p.property⟩
    have he : extendFaceMask (A:=A) v = u.val := by
      funext p
      by_cases hp : p.val ∈ matroidPart A hA c
      · simp [extendFaceMask,v,hp]
      · have hu := (mem_componentKernel _ _).mp u.property |>.2 p
          (mt (matroidPart_mem_iff A hA c p).mpr hp)
        simp [extendFaceMask,hp,hu]
    exact ⟨v,LinearMap.mem_ker.mpr (by
      rw [← binaryFaceBoundary_extendFaceMask (matroidPart_subset A hA c) v,he]
      exact LinearMap.mem_ker.mp ((mem_componentKernel _ _).mp u.property).1)⟩
  left_inv u := by
    apply Subtype.ext
    funext p
    simp [extendFaceMask,p.property]
  right_inv u := by
    apply Subtype.ext
    funext p
    change extendFaceMask (fun q => u.val ⟨q.val,matroidPart_subset A hA c q.property⟩) p = u.val p
    by_cases hp : p.val ∈ matroidPart A hA c
    · simp [extendFaceMask,hp]
    · have hu := (mem_componentKernel _ _).mp u.property |>.2 p
        (mt (matroidPart_mem_iff A hA c p).mpr hp)
      simp [extendFaceMask,hp,hu]
  map_add' u v := by
    apply Subtype.ext
    funext p
    change extendFaceMask (fun q => u.val q+v.val q) p =
      extendFaceMask u.val p+extendFaceMask v.val p
    unfold extendFaceMask
    split_ifs <;> simp
  map_smul' r u := by
    apply Subtype.ext
    funext p
    change extendFaceMask (fun q => r*u.val q) p = r*extendFaceMask u.val p
    unfold extendFaceMask
    split_ifs <;> simp

omit [∀ i : Fin 4,NeZero (L i)] in
/-- The actual component kernel has no further multiplicative
stabilizer components. -/
theorem component_stabilizer_constant
    (u : stabilizer (binaryKernel (matroidPart A hA c)) (matroidPart_even A hA c))
    (p q : matroidPart A hA c) : u.val p = u.val q := by
  classical
  let w : A → F₂ := extendFaceMask u.val
  have hw : w ∈ stabilizer (binaryKernel A) hA := by
    refine (mem_stabilizer _ _).mpr ⟨?_,fun v hv => ?_⟩
    · exact (mem_componentKernel _ _).mp (extendPart_mem A hA c
        ⟨u.val,(mem_stabilizer _ _).mp u.property |>.1⟩) |>.1
    · let z := (componentKernelEquivPart A hA c).symm (componentProjection _ _ c ⟨v,hv⟩)
      have hz : u.val*z.val ∈ binaryKernel (matroidPart A hA c) :=
        (mem_stabilizer _ _).mp u.property |>.2 _ z.property
      have he : w*v = extendFaceMask (u.val*z.val) := by
        funext x
        by_cases hx : x.val ∈ matroidPart A hA c
        · have hcx := (matroidPart_mem_iff A hA c x).mp hx
          change extendFaceMask u.val x*v x = extendFaceMask (u.val*z.val) x
          have hzx : z.val ⟨x.val,hx⟩ = v x := by
            change (componentProjection (binaryKernel A) hA c ⟨v,hv⟩).val x = v x
            change componentIndicator (binaryKernel A) hA c x*v x = v x
            simp [componentIndicator,hcx]
          simp [extendFaceMask,hx,hzx]
        · simp [w,extendFaceMask,hx]
      rw [he]
      exact (mem_componentKernel _ _).mp (extendPart_mem A hA c ⟨_,hz⟩) |>.1
  let p' : A := ⟨p.val,matroidPart_subset A hA c p.property⟩
  let q' : A := ⟨q.val,matroidPart_subset A hA c q.property⟩
  have hp := (matroidPart_mem_iff A hA c p').mp p.property
  have hq := (matroidPart_mem_iff A hA c q').mp q.property
  have h := (componentOf_eq (binaryKernel A) hA).mp (hp.trans hq.symm) ⟨w,hw⟩
  simpa [w,extendFaceMask,p',q',p.property,q.property] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
