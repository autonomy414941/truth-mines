module
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Lefschetz

/-!
# Primitive decomposition of flat compact complex tori

For the existing smooth de Rham quotient, a primitive class is killed by
the defining Kähler power. The complementary-degree Hard Lefschetz
isomorphism splits off the primitive kernel at each step. The resulting
equivalence is the literal finite sum of Kähler powers in both degree
ranges. This is the primitive-decomposition part of Arapura, Theorem
13.1.1, for compact complex tori with a flat metric.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusLefschetz

open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusLefschetzWedge
open Module

noncomputable section

section LinearSplitting

variable {A H C : Type*} [AddCommGroup A] [AddCommGroup H] [AddCommGroup C]
    [Module ℂ A] [Module ℂ H] [Module ℂ C]

/-- A map that is an isomorphism on a given section has an explicit kernel complement. -/
private def kernelComplement
    (j : A →ₗ[ℂ] H) (p : H →ₗ[ℂ] C) (e : A ≃ₗ[ℂ] C)
    (he : ∀ a, e a = p (j a)) : (p.ker × A) ≃ₗ[ℂ] H := by
  let f : p.ker × A →ₗ[ℂ] H := (p.ker.subtype.comp (LinearMap.fst ℂ p.ker A)) +
    (j.comp (LinearMap.snd ℂ p.ker A))
  have hcomp (q : H) : p (q - j (e.symm (p q))) = 0 := by
    rw [map_sub, ← he, LinearEquiv.apply_symm_apply, sub_self]
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    change x.val + j a = y.val + j b at h
    have heq : e a = e b := by
      have hh := congrArg p h
      simpa only [map_add, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        zero_add, ← he] using hh
    have hab := e.injective heq
    cases hab
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro q
    refine ⟨⟨⟨q - j (e.symm (p q)), LinearMap.mem_ker.mpr (hcomp q)⟩, e.symm (p q)⟩, ?_⟩
    change q - j (e.symm (p q)) + j (e.symm (p q)) = q
    exact sub_add_cancel _ _

end LinearSplitting

section Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)

/-- Transport smooth de Rham classes along equality of degrees. -/
def deRhamDegreeCast {a b : ℕ} (h : a = b) :
    TorusDeRhamCohomology L a ≃ₗ[ℂ] TorusDeRhamCohomology L b := by
  subst b
  exact LinearEquiv.refl ℂ _

private abbrev step (k : ℕ) := cohomWedgePairs L (leftCoordinate B) (rightCoordinate B) k

private theorem step_cast {a b : ℕ} (h : a = b) (x : TorusDeRhamCohomology L a) :
    deRhamDegreeCast L (congrArg (fun d => d+2) h) (step L B a x) =
      step L B b (deRhamDegreeCast L h x) := by
  subst b
  rfl

private theorem iter_one_prepend (k r : ℕ) (x : TorusDeRhamCohomology L k) :
    deRhamDegreeCast L (by omega : k+2*(r+1) = (k+2)+2*r)
      (iterCohom B L k (r+1) x) = iterCohom B L (k+2) r (step L B k x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : k+2*(r+1) = (k+2)+2*r := by omega
    change deRhamDegreeCast L (congrArg (fun d => d+2) h)
        (step L B (k+2*(r+1)) (iterCohom B L k (r+1) x)) =
      step L B ((k+2)+2*r) (iterCohom B L (k+2) r (step L B k x))
    rw [step_cast L B h, ih]

private theorem iter_one_prepend_of_eq (k r s : ℕ) (hs : s=r+1)
    (x : TorusDeRhamCohomology L k) :
    deRhamDegreeCast L (by omega : k+2*s = (k+2)+2*r)
      (iterCohom B L k s x) = iterCohom B L (k+2) r (step L B k x) := by
  subst s
  exact iter_one_prepend L B k r x

/-- The primitive subspace: the kernel of the defining Kähler power through the middle degree,
and zero in higher degrees. -/
def torusPrimitiveSubmodule (k : ℕ) : Submodule ℂ (TorusDeRhamCohomology L k) :=
  if k ≤ n then (iterCohom B L k (n-k+1)).ker else ⊥

theorem torusPrimitiveSubmodule_eq_ker (k : ℕ) (hk : k ≤ n) :
    torusPrimitiveSubmodule L B k = (iterCohom B L k (n-k+1)).ker :=
  if_pos hk

theorem torusPrimitiveSubmodule_eq_bot (k : ℕ) (hk : n < k) :
    torusPrimitiveSubmodule L B k = ⊥ :=
  if_neg (not_le.mpr hk)

private def primitiveFirstSplit (k : ℕ) (hk : k+2 ≤ n) :
    (torusPrimitiveSubmodule L B (k+2) × TorusDeRhamCohomology L k) ≃ₗ[ℂ] TorusDeRhamCohomology L (k+2) := by
  let r := n-(k+2)+1
  have hs : n-k = r+1 := by dsimp [r]; omega
  let p := iterCohom B L (k+2) r
  let e := (torusHardLefschetz B L k (by omega)).trans
    (deRhamDegreeCast L (by omega : k+2*(n-k) = (k+2)+2*r))
  have he (a : TorusDeRhamCohomology L k) : e a = p (step L B k a) := by
    simpa only [e,p,LinearEquiv.trans_apply,torusHardLefschetz,LinearEquiv.ofBijective_apply]
      using iter_one_prepend_of_eq L B k r (n-k) hs a
  exact ((LinearEquiv.ofEq _ p.ker (torusPrimitiveSubmodule_eq_ker L B (k+2) hk)).prodCongr
    (LinearEquiv.refl ℂ _)).trans (kernelComplement (step L B k) p e he)

include B in
private theorem highAltSubsingleton (k : ℕ) (hk : 2*n < k) : Subsingleton (Alt k E) := by
  refine ⟨fun a b => ?_⟩
  apply (encode B k).injective
  apply Subtype.ext
  funext s
  rw [encode_apply, encode_apply]
  have hs : s.card ≤ n*2 := by
    simpa only [TorusLefschetzPairs.Index, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] using Finset.card_le_univ s
  have hne : s.card ≠ k := by omega
  simp only [dite_eq_right hne]

include B in
/-- The smooth de Rham groups vanish above the real dimension. -/
theorem deRhamAboveTop (k : ℕ) (hk : 2*n < k) :
    Subsingleton (TorusDeRhamCohomology L k) := by
  letI := highAltSubsingleton B k hk
  refine ⟨fun a b => (torusDeRhamEquiv L k).symm.injective ?_⟩
  exact Subsingleton.elim _ _

private theorem primitive_eq_top_low (k : ℕ) (hk : k ≤ n) (hlow : k < 2) :
    torusPrimitiveSubmodule L B k = ⊤ := by
  have hdeg : 2*n < k+2*(n-k+1) := by omega
  letI := deRhamAboveTop L B (k+2*(n-k+1)) hdeg
  ext x
  simp only [torusPrimitiveSubmodule_eq_ker L B k hk, LinearMap.mem_ker,
    Submodule.mem_top, iff_true]
  exact Subsingleton.elim _ _

private def primitiveLowEquiv (k : ℕ) (hk : k ≤ n) (hlow : k < 2) :
    torusPrimitiveSubmodule L B k ≃ₗ[ℂ] TorusDeRhamCohomology L k :=
  LinearEquiv.ofBijective (torusPrimitiveSubmodule L B k).subtype ⟨Subtype.val_injective, fun x => by
    have hx : x ∈ torusPrimitiveSubmodule L B k := by
      rw [primitive_eq_top_low L B k hk hlow]
      trivial
    exact ⟨⟨x,hx⟩,rfl⟩⟩

private def primitiveCast {a b : ℕ} (h : a = b) :
    torusPrimitiveSubmodule L B a ≃ₗ[ℂ] torusPrimitiveSubmodule L B b := by
  subst b
  exact LinearEquiv.refl ℂ _

private def splitDependent {m : ℕ} (A : Fin (m+1) → Type*)
    [∀ j, AddCommGroup (A j)] [∀ j, Module ℂ (A j)] :
    ((j : Fin (m+1)) → A j) ≃ₗ[ℂ] (A 0 × ((j : Fin m) → A j.succ)) where
  toFun f := (f 0,fun j => f j.succ)
  invFun g := Fin.cases g.1 g.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv g := by
    apply Prod.ext
    · rfl
    · funext j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem primitiveFirstSplit_apply (k : ℕ) (hk : k+2 ≤ n)
    (u : torusPrimitiveSubmodule L B (k+2)) (x : TorusDeRhamCohomology L k) :
    primitiveFirstSplit L B k hk (u,x) = u.val + step L B k x := by
  simp only [primitiveFirstSplit, kernelComplement, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.ofBijective_apply]
  rfl

private theorem primitiveCast_coe {a b : ℕ} (h : a = b)
    (x : torusPrimitiveSubmodule L B a) :
    (primitiveCast L B h x).val = deRhamDegreeCast L h x.val := by
  subst b
  rfl

private theorem cast_iter_successor {a a' k r : ℕ} (h : a=a') (hm : a'+2*r=k)
    (x : TorusDeRhamCohomology L a) :
    deRhamDegreeCast L (by omega : a+2*(r+1)=k+2) (iterCohom B L a (r+1) x) =
      step L B k (deRhamDegreeCast L hm (iterCohom B L a' r (deRhamDegreeCast L h x))) := by
  subst a'
  subst k
  rfl

/-- The chosen primitive degree plus the added Kähler degree is the target degree. -/
theorem primitiveDegreeIndex (k : ℕ) (j : Fin (k/2+1)) : k-2*j.val+2*j.val=k := by
  have hl := j.isLt
  omega

/-- Apply a Kähler power to one of the primitive summands in a fixed degree. -/
def primitiveTerm (k : ℕ) (j : Fin (k/2+1)) :
    torusPrimitiveSubmodule L B (k-2*j.val) →ₗ[ℂ] TorusDeRhamCohomology L k :=
  (deRhamDegreeCast L (primitiveDegreeIndex k j)).toLinearMap.comp
    ((iterCohom B L (k-2*j.val) j.val).comp (torusPrimitiveSubmodule L B (k-2*j.val)).subtype)

/-- Add all the Kähler powers of the primitive summands. -/
def primitiveSum (k : ℕ) :
    ((j : Fin (k/2+1)) → torusPrimitiveSubmodule L B (k-2*j.val)) →ₗ[ℂ] TorusDeRhamCohomology L k :=
  ∑ j, (primitiveTerm L B k j).comp (LinearMap.proj j)

private theorem primitiveSum_eval (k : ℕ)
    (p : (j : Fin (k/2+1)) → torusPrimitiveSubmodule L B (k-2*j.val)) :
    primitiveSum L B k p = ∑ j, primitiveTerm L B k j (p j) := by
  simp only [primitiveSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem lowIndex (k : ℕ) (hk : k < 2) (i : Fin (k/2+1)) : i=0 := by
  have hi := i.isLt
  apply Fin.ext
  change i.val = 0
  omega

private theorem primitiveSum_low (k : ℕ) (hlow : k < 2)
    (p : (j : Fin (k/2+1)) → torusPrimitiveSubmodule L B (k-2*j.val)) :
    primitiveSum L B k p = (p 0).val := by
  rw [primitiveSum_eval, Finset.sum_eq_single 0]
  · rfl
  · intro i _ hi
    exact False.elim (hi (lowIndex k hlow i))
  · simp

private theorem primitiveSum_bijective_low (k : ℕ) (hk : k ≤ n) (hlow : k < 2) :
    Function.Bijective (primitiveSum L B k) := by
  refine ⟨?_, ?_⟩
  · intro p q h
    rw [primitiveSum_low L B k hlow, primitiveSum_low L B k hlow] at h
    funext i
    rw [lowIndex k hlow i]
    exact Subtype.ext h
  · intro y
    let e := primitiveLowEquiv L B k hk hlow
    let a := e.symm y
    have hidx (j : Fin (k/2+1)) : k = k-2*j.val := by
      rw [lowIndex k hlow j]
      rfl
    refine ⟨fun j => primitiveCast L B (hidx j) a, ?_⟩
    rw [primitiveSum_low L B k hlow]
    change a.val = y
    exact e.apply_symm_apply y

/-- The canonical primitive sum is bijective in every degree through the middle. -/
theorem primitiveSum_bijective : ∀ k : ℕ, k ≤ n → Function.Bijective (primitiveSum L B k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hlow : k < 2
    · exact primitiveSum_bijective_low L B k hk hlow
    · obtain ⟨l,rfl⟩ : ∃ l, k=l+2 := ⟨k-2,by omega⟩
      let m := l/2+1
      have hcard : (l+2)/2+1 = m+1 := by dsimp [m]; omega
      let eI : Fin ((l+2)/2+1) ≃ Fin (m+1) := finCongr hcard
      have hsv (j : Fin (m+1)) : (eI.symm j).val = j.val := by rfl
      let P (j : Fin ((l+2)/2+1)) : Type _ := ↥(torusPrimitiveSubmodule L B (l+2-2*j.val))
      let pre := LinearEquiv.piCongrLeft' ℂ P eI
      let split := pre.trans (splitDependent (fun j => P (eI.symm j)))
      have hh : l+2-2*(eI.symm 0).val=l+2 := by rw [hsv]; simp
      have ht (j : Fin m) : l+2-2*(eI.symm j.succ).val=l-2*j.val := by
        rw [hsv,Fin.val_succ]; omega
      let head := primitiveCast L B hh
      let tail := LinearEquiv.piCongrRight (fun j => primitiveCast L B (ht j))
      let lower := LinearEquiv.ofBijective (primitiveSum L B l) (ih l (by omega) (by omega))
      let f := split.trans ((head.prodCongr (tail.trans lower)).trans (primitiveFirstSplit L B l hk))
      have hf (p : (j : Fin ((l+2)/2+1)) → torusPrimitiveSubmodule L B (l+2-2*j.val)) :
          primitiveSum L B (l+2) p = f p := by
        let g (i : Fin ((l+2)/2+1)) := primitiveTerm L B (l+2) i (p i)
        have hsum : primitiveSum L B (l+2) p = ∑ i, g (eI.symm i) := by
          rw [primitiveSum_eval]
          exact (eI.symm.sum_comp g).symm
        rw [hsum, Fin.sum_univ_succ]
        have hfp : f p =
            primitiveFirstSplit L B l hk
              (primitiveCast L B hh (p (eI.symm 0)),
                primitiveSum L B l (fun j => primitiveCast L B (ht j) (p (eI.symm j.succ)))) := by
          simp only [f,split,pre,splitDependent,LinearEquiv.trans_apply,
            LinearEquiv.piCongrLeft'_apply, LinearEquiv.prodCongr_apply,
            LinearEquiv.piCongrRight_apply, head,tail,lower,LinearEquiv.ofBijective_apply]
          rfl
        rw [hfp, primitiveFirstSplit_apply, primitiveSum_eval, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        simp only [g, primitiveTerm, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Submodule.subtype_apply, primitiveCast_coe]
        exact cast_iter_successor L B (ht j) (primitiveDegreeIndex l j) (p (eI.symm j.succ)).val
      rw [show (⇑(primitiveSum L B (l+2))) = ⇑f from funext hf]
      exact f.bijective

/-- The primitive Lefschetz decomposition through the middle degree. -/
def primitiveDecomposition (k : ℕ) (hk : k ≤ n) :
    ((j : Fin (k/2+1)) → torusPrimitiveSubmodule L B (k-2*j.val)) ≃ₗ[ℂ] TorusDeRhamCohomology L k :=
  LinearEquiv.ofBijective (primitiveSum L B k) (primitiveSum_bijective L B k hk)

/-- The low-degree decomposition is the sum of the actual Kähler powers. -/
theorem primitiveDecomposition_apply (k : ℕ) (hk : k ≤ n)
    (p : (j : Fin (k/2+1)) → torusPrimitiveSubmodule L B (k-2*j.val)) :
    primitiveDecomposition L B k hk p =
      ∑ j, deRhamDegreeCast L (primitiveDegreeIndex k j) (iterCohom B L (k-2*j.val) j.val (p j).val) := by
  simp only [primitiveDecomposition, LinearEquiv.ofBijective_apply, primitiveSum_eval,
    primitiveTerm, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]

private theorem iter_comp_transport (k r s : ℕ) (x : TorusDeRhamCohomology L k) :
    deRhamDegreeCast L (by omega : k+2*(r+s) = (k+2*r)+2*s)
      (iterCohom B L k (r+s) x) =
        iterCohom B L (k+2*r) s (iterCohom B L k r x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h : k+2*(r+s) = (k+2*r)+2*s := by omega
    change deRhamDegreeCast L (congrArg (fun d=>d+2) h)
        (step L B (k+2*(r+s)) (iterCohom B L k (r+s) x)) =
      step L B ((k+2*r)+2*s) (iterCohom B L (k+2*r) s (iterCohom B L k r x))
    rw [step_cast L B h, ih]

private theorem cast_iter_comp_result {a d out r s : ℕ}
    (hd : a+2*r=d) (hout : d+2*s=out) (x : TorusDeRhamCohomology L a) :
    deRhamDegreeCast L hout (iterCohom B L d s (deRhamDegreeCast L hd (iterCohom B L a r x))) =
      deRhamDegreeCast L (by omega : a+2*(r+s)=out) (iterCohom B L a (r+s) x) := by
  subst d
  subst out
  exact (iter_comp_transport L B a r s x).symm

/-- The primitive Lefschetz decomposition above the middle degree. -/
def primitiveDecompositionHigh (k : ℕ) (hl : n ≤ k) (hu : k ≤ 2*n) :
    ((j : Fin ((2*n-k)/2+1)) → torusPrimitiveSubmodule L B ((2*n-k)-2*j.val)) ≃ₗ[ℂ] TorusDeRhamCohomology L k :=
  (primitiveDecomposition L B (2*n-k) (by omega)).trans
    ((torusHardLefschetz B L (2*n-k) (by omega)).trans
      (deRhamDegreeCast L (by omega : (2*n-k)+2*(n-(2*n-k))=k)))

/-- The high-degree decomposition uses the additional complementary-degree Kähler power. -/
theorem primitiveDecompositionHigh_apply (k : ℕ) (hl : n ≤ k) (hu : k ≤ 2*n)
    (p : (j : Fin ((2*n-k)/2+1)) → torusPrimitiveSubmodule L B ((2*n-k)-2*j.val)) :
    primitiveDecompositionHigh L B k hl hu p =
      ∑ j, deRhamDegreeCast L (by have hs := primitiveDegreeIndex (2*n-k) j; omega :
          ((2*n-k)-2*j.val)+2*(j.val+(n-(2*n-k)))=k)
        (iterCohom B L ((2*n-k)-2*j.val) (j.val+(n-(2*n-k))) (p j).val) := by
  simp only [primitiveDecompositionHigh, LinearEquiv.trans_apply, torusHardLefschetz,
    LinearEquiv.ofBijective_apply, primitiveDecomposition_apply, map_sum]
  exact Finset.sum_congr rfl (fun j _ => cast_iter_comp_result L B (primitiveDegreeIndex (2*n-k) j)
    (by omega : (2*n-k)+2*(n-(2*n-k))=k) (p j).val)

end Primitive

section Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b c : OrthonormalBasis (Fin n) ℂ E)

/-- Primitive cohomology depends on the flat metric, not the chosen orthonormal frame. -/
theorem torusPrimitiveSubmodule_orthonormal_congr (k : ℕ) :
    torusPrimitiveSubmodule L b.toBasis k = torusPrimitiveSubmodule L c.toBasis k := by
  by_cases hk : k ≤ n
  · rw [torusPrimitiveSubmodule_eq_ker L b.toBasis k hk,
      torusPrimitiveSubmodule_eq_ker L c.toBasis k hk, iterCohom_orthonormal_congr b c L]
  · rw [torusPrimitiveSubmodule_eq_bot L b.toBasis k (lt_of_not_ge hk),
      torusPrimitiveSubmodule_eq_bot L c.toBasis k (lt_of_not_ge hk)]

end Orthonormal

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusLefschetz

end
