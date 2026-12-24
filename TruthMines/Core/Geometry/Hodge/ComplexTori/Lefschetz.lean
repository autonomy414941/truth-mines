module
public import TruthMines.Core.Geometry.Hodge.ComplexTori.LefschetzPairs
public import TruthMines.Core.Geometry.Hodge.ComplexTori.LefschetzWedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeWeights
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultSymbols
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.AlgebraTower
import Mathlib.Tactic.FinCases

/-!
# Hard Lefschetz on compact complex tori with a flat Kähler metric

The flat Hermitian metric determines a positive, real, closed two-form of type
(1, 1). Its multiple exterior product gives an equivalence from degree k to
degree 2n-k, for every k ≤ n, on the existing smooth complex de Rham quotient.
No polarization of the torus is assumed.

Use the unique translation-invariant representative of each cohomology class.
On the actual finite-dimensional alternating covectors, Mathlib's exterior-power
basis identifies the multiplication with the paired-index raising operator.
In particular, the finite coefficient calculation is not a substitute for the
smooth differential, its cohomology, or the geometric action.

Reference: Donu Arapura, Algebraic Geometry over the Complex Numbers,
Theorem 13.1.1 (Hard Lefschetz), here for compact tori with flat metrics.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge

namespace TorusLefschetzCoefficients

open TruthMines.Core.Geometry.Hodge.TorusHodge
open Set Module
open scoped BigOperators
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [LinearOrder I] [Fintype I] {k : ℕ}

def tuple (b : Basis I ℝ E) (s : powersetCard I k) : Fin k → E :=
  b ∘ s.val.orderEmbOfFin s.property

def coeffLinear (b : Basis I ℝ E) : Alt k E →ₗ[ℂ] (powersetCard I k → ℂ) where
  toFun a s := a (tuple b s)
  map_add' a c := by funext s; rfl
  map_smul' z a := by funext s; rfl

theorem coeffLinear_apply (b : Basis I ℝ E) (a : Alt k E) (s : powersetCard I k) :
    coeffLinear b a s = a (tuple b s) := rfl

theorem coeffLinear_injective (b : Basis I ℝ E) :
    Function.Injective (coeffLinear (k := k) b) := by
  intro a c h
  suffices he : a.toAlternatingMap = c.toAlternatingMap from
    ContinuousAlternatingMap.toAlternatingMap_injective he
  apply exteriorPower.alternatingMapLinearEquiv.injective
  apply (b.exteriorPower k).ext
  intro s
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun h s

def basisAlt (b : Basis I ℝ E) (s : powersetCard I k) : E [⋀^Fin k]→ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv.symm (exteriorPower.ιMultiDual ℝ k b s)

theorem basisAlt_apply (b : Basis I ℝ E) (s : powersetCard I k) (v : Fin k → E) :
    basisAlt b s v = (Matrix.of (fun i j => b.coord (s.val.orderEmbOfFin s.property j) (v i))).det := by
  simp only [basisAlt, exteriorPower.alternatingMapLinearEquiv_symm_apply,
    LinearMap.compAlternatingMap_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    powersetCard.ofFinEmbEquiv_symm_apply]

theorem basisAlt_continuous (b : Basis I ℝ E) (s : powersetCard I k) :
    Continuous (basisAlt b s) := by
  have h : (⇑(basisAlt b s) : (Fin k → E) → ℝ) = fun v =>
      (Matrix.of (fun i j => b.coord (s.val.orderEmbOfFin s.property j) (v i))).det :=
    funext (basisAlt_apply b s)
  rw [h]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact ((b.coord _).continuous_of_finiteDimensional).comp (continuous_apply i)

def realBasisCovector (b : Basis I ℝ E) (s : powersetCard I k) : E [⋀^Fin k]→L[ℝ] ℝ :=
  { (basisAlt b s) with
    cont := basisAlt_continuous b s }

def complexBasisCovector (b : Basis I ℝ E) (s : powersetCard I k) : Alt k E :=
  Complex.ofRealCLM.compContinuousAlternatingMap (realBasisCovector b s)

theorem coeff_complexBasisCovector (b : Basis I ℝ E) (s t : powersetCard I k) :
    coeffLinear b (complexBasisCovector b s) t = if s = t then 1 else 0 := by
  classical
  have h (v : Fin k → E) : complexBasisCovector b s v = (basisAlt b s v : ℝ) := rfl
  have ht : exteriorPower.ιMulti ℝ k (tuple b t) = exteriorPower.ιMulti_family ℝ k b t := by
    rw [exteriorPower.ιMulti_family, tuple, powersetCard.ofFinEmbEquiv_symm_apply]
  rw [coeffLinear_apply, h, basisAlt, exteriorPower.alternatingMapLinearEquiv_symm_apply,
    LinearMap.compAlternatingMap_apply, ht]
  by_cases hs : s = t
  · subst t
    simp [exteriorPower.ιMultiDual_apply_diag]
  · simp [hs, exteriorPower.ιMultiDual_apply_nondiag]

theorem coeffLinear_sum (b : Basis I ℝ E) (c : powersetCard I k → ℂ) :
    coeffLinear b (∑ s, c s • complexBasisCovector b s) = c := by
  classical
  funext t
  let A : Alt k E →ₗ[ℂ] ℂ := (LinearMap.proj t).comp (coeffLinear b)
  change A (∑ s, c s • complexBasisCovector b s) = c t
  simp only [map_sum, map_smul, A, LinearMap.comp_apply, LinearMap.proj_apply, coeff_complexBasisCovector]
  rw [Finset.sum_eq_single t]
  · simp [smul_eq_mul]
  · intro s _ hs
    simp [hs]
  · simp

theorem coeffLinear_surjective (b : Basis I ℝ E) :
    Function.Surjective (coeffLinear (k := k) b) :=
  fun c => ⟨∑ s, c s • complexBasisCovector b s, coeffLinear_sum b c⟩

theorem sum_coeffLinear_smul_complexBasisCovector (b : Basis I ℝ E) (a : Alt k E) :
    (∑ s, coeffLinear b a s • complexBasisCovector b s) = a :=
  coeffLinear_injective b (coeffLinear_sum b (coeffLinear b a))

def coeffEquiv (b : Basis I ℝ E) : Alt k E ≃ₗ[ℂ] (powersetCard I k → ℂ) :=
  LinearEquiv.ofBijective (coeffLinear b) ⟨coeffLinear_injective b, coeffLinear_surjective b⟩

end
end TorusLefschetzCoefficients

namespace TorusLefschetzPairSign

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols
open Set Module
open TorusLefschetzWedge (coordinate)
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [LinearOrder I] [Fintype I] {k : ℕ}

theorem coordinate_basis (b : Basis I ℝ E) (i j : I) :
    coordinate b i (b j) = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j <;> simp [coordinate, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm, h]

theorem leftWedge_basis_at (b : Basis I ℝ E) (i : I) (a : Alt k E) (f : Fin (k+1) → I)
    (hf : Function.Injective f) (t : Fin (k+1)) (ht : f t = i) :
    leftWedge (coordinate b i) a (b ∘ f) =
      (-1 : ℤ)^(t : ℕ) • a (b ∘ t.removeNth f) := by
  rw [leftWedge_apply, Finset.sum_eq_single t]
  · simp only [Function.comp_apply, coordinate_basis, ht, ite_true, one_mul]
    rfl
  · intro j _ hj
    have h : i ≠ f j := fun h => hj (hf (h.symm.trans ht.symm))
    simp only [Function.comp_apply, coordinate_basis, h, ite_false, zero_mul, smul_zero]
  · simp

theorem leftWedge_basis_missing (b : Basis I ℝ E) (i : I) (a : Alt k E) (f : Fin (k+1) → I)
    (hi : i ∉ Set.range f) : leftWedge (coordinate b i) a (b ∘ f) = 0 := by
  rw [leftWedge_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : i ≠ f j := fun h => hi ⟨j, h.symm⟩
  simp only [Function.comp_apply, coordinate_basis, h, ite_false, zero_mul, smul_zero]

def removeAdjacent (f : Fin (k+2) → I) (t : Fin (k+1)) : Fin k → I :=
  t.removeNth (t.castSucc.removeNth f)

theorem leftWedge_pair_adjacent (b : Basis I ℝ E) (i j : I) (a : Alt k E)
    (f : Fin (k+2) → I) (hf : Function.Injective f) (t : Fin (k+1))
    (hi : f t.castSucc = i) (hj : f t.succ = j) :
    leftWedge (coordinate b i) (leftWedge (coordinate b j) a) (b ∘ f) =
      a (b ∘ removeAdjacent f t) := by
  have hft : Function.Injective (t.castSucc.removeNth f) :=
    hf.comp Fin.succAbove_right_injective
  have hjt : (t.castSucc.removeNth f) t = j := by
    change f (t.castSucc.succAbove t) = j
    rw [Fin.succAbove_castSucc_self, hj]
  rw [leftWedge_basis_at b i _ f hf t.castSucc hi,
    leftWedge_basis_at b j a _ hft t hjt, smul_smul]
  change ((-1 : ℤ)^(t : ℕ) * (-1 : ℤ)^(t : ℕ)) • a (b ∘ removeAdjacent f t) = _
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem exists_adjacent_ranks (f : Fin (k+2) → I) (hf : StrictMono f) {i j : I}
    (hi : i ∈ Set.range f) (hj : j ∈ Set.range f) (hij : i < j)
    (hadj : ∀ x : I, i < x → x < j → False) :
    ∃ t : Fin (k+1), f t.castSucc = i ∧ f t.succ = j := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨q,hq⟩ := hj
  have hlt : p < q := hf.lt_iff_lt.1 (by rwa [hp,hq])
  have hle : (q : ℕ) ≤ p+1 := by
    by_contra! h
    let m : Fin (k+2) := ⟨p+1, Nat.lt_trans h q.isLt⟩
    apply hadj (f m)
    · rw [← hp]
      exact hf (by change (p : ℕ) < p+1; omega)
    · rw [← hq]
      exact hf (by exact h)
  let t : Fin (k+1) := ⟨p, by omega⟩
  refine ⟨t, ?_, ?_⟩
  · exact hp
  · have hm : t.succ = q := Fin.ext (by change (p : ℕ)+1 = (q : ℕ); omega)
    simpa only [hm] using hq

theorem removeAdjacent_eq_sorted (s : Finset I) (hs : s.card = k+2) (t : Fin (k+1)) :
    let f := s.orderEmbOfFin hs
    let tset := (s.erase (f t.castSucc)).erase (f t.succ)
    ∃ h : tset.card = k, removeAdjacent f t = tset.orderEmbOfFin h := by
  classical
  let f := s.orderEmbOfFin hs
  let tset := (s.erase (f t.castSucc)).erase (f t.succ)
  change ∃ h : tset.card = k, removeAdjacent f t = tset.orderEmbOfFin h
  have hne : f t.succ ≠ f t.castSucc := by
    intro h
    have h' := f.injective h
    have := congrArg Fin.val h'
    simp at this
  have hmem : f t.succ ∈ s.erase (f t.castSucc) :=
    Finset.mem_erase.2 ⟨hne, s.orderEmbOfFin_mem hs _⟩
  have hcard : tset.card = k := by
    change ((s.erase (f t.castSucc)).erase (f t.succ)).card = k
    have hm : f t.castSucc ∈ s := s.orderEmbOfFin_mem hs t.castSucc
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hm, hs]
    omega
  refine ⟨hcard, Finset.orderEmbOfFin_unique hcard ?_ ?_⟩
  · intro u
    have h₁ : f (t.castSucc.succAbove (t.succAbove u)) ≠ f t.castSucc :=
      fun h => Fin.succAbove_ne _ _ (f.injective h)
    have h₂ : f (t.castSucc.succAbove (t.succAbove u)) ≠ f t.succ := by
      intro h
      have e := f.injective h
      rw [← Fin.succAbove_castSucc_self t] at e
      exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective e)
    exact Finset.mem_erase.2 ⟨h₂, Finset.mem_erase.2
      ⟨h₁, s.orderEmbOfFin_mem hs _⟩⟩
  · exact (f.strictMono.comp (Fin.succAboveOrderEmb t.castSucc).strictMono).comp
      (Fin.succAboveOrderEmb t).strictMono

end
end TorusLefschetzPairSign

namespace TorusLefschetzFrame

open Module TruthMines.Core.Geometry.Hodge.TorusHodge
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

def boolToFin : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem boolToFin_false : boolToFin false = 0 := rfl
@[simp] theorem boolToFin_true : boolToFin true = 1 := rfl

def pairIndex (n : ℕ) : (Fin n × Bool) ≃ Fin (n*2) :=
  (Equiv.prodCongr (Equiv.refl _) boolToFin).trans finProdFinEquiv

theorem pairIndex_val (i : Fin n) (b : Bool) :
    (pairIndex n (i,b) : ℕ) = 2 * (i : ℕ) + if b then 1 else 0 := by
  change (boolToFin b : ℕ) + 2 * (i : ℕ) = 2 * (i : ℕ) + if b then 1 else 0
  cases b <;> simp <;> omega

theorem pair_lt (i : Fin n) : pairIndex n (i,false) < pairIndex n (i,true) := by
  change (pairIndex n (i,false) : ℕ) < (pairIndex n (i,true) : ℕ)
  simp only [pairIndex_val, Bool.false_eq_true, ite_false, add_zero, ite_true]
  omega

theorem pair_no_between (i : Fin n) (x : Fin (n*2)) :
    pairIndex n (i,false) < x → x < pairIndex n (i,true) → False := by
  intro h₁ h₂
  change (pairIndex n (i,false) : ℕ) < (x : ℕ) at h₁
  change (x : ℕ) < (pairIndex n (i,true) : ℕ) at h₂
  simp only [pairIndex_val, Bool.false_eq_true, ite_false, add_zero, ite_true] at h₁ h₂
  omega

def realFrame (B : Basis (Fin n) ℂ E) : Basis (Fin (n*2)) ℝ E :=
  (Complex.basisOneI.smulTower' B).reindex finProdFinEquiv

theorem realFrame_repr (B : Basis (Fin n) ℂ E) (x : E) (i : Fin n) (j : Bool) :
    (realFrame B).repr x (pairIndex n (i,j)) =
      Complex.basisOneI.repr (B.repr x i) (boolToFin j) := by
  have he : finProdFinEquiv.symm (pairIndex n (i,j)) = (i,boolToFin j) := by
    change finProdFinEquiv.symm (finProdFinEquiv (i,boolToFin j)) = _
    exact finProdFinEquiv.symm_apply_apply _
  rw [realFrame, Basis.repr_reindex_apply, he, Basis.smulTower'_repr_mk]

theorem realFrame_repr_false (B : Basis (Fin n) ℂ E) (x : E) (i : Fin n) :
    (realFrame B).repr x (pairIndex n (i,false)) = (B.repr x i).re := by
  rw [realFrame_repr, boolToFin_false]
  simp

theorem realFrame_repr_true (B : Basis (Fin n) ℂ E) (x : E) (i : Fin n) :
    (realFrame B).repr x (pairIndex n (i,true)) = (B.repr x i).im := by
  rw [realFrame_repr, boolToFin_true]
  simp

end
end TorusLefschetzFrame

namespace TorusLefschetz

open TruthMines.Core.Geometry.Hodge TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols
open TorusLefschetzCoefficients TorusLefschetzPairSign
open TorusLefschetzPairs TorusLefschetzFrame
open Set Module
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)

/-- Extend the coefficients of a fixed degree by zero. -/
def degreeEval (k : ℕ) : degree (P := Fin n) k ≃ₗ[ℂ] (powersetCard (Index (Fin n)) k → ℂ) where
  toFun f s := f.val s.val
  invFun c := ⟨fun s => if h : s.card = k then c ⟨s,h⟩ else 0, by
    intro s hs
    exact dif_neg hs⟩
  left_inv f := by
    apply Subtype.ext
    funext s
    by_cases hs : s.card = k
    · exact dif_pos hs
    · exact (dif_neg hs).trans (f.property s hs).symm
  right_inv c := by
    funext s
    exact dif_pos s.property
  map_add' f g := rfl
  map_smul' z f := rfl

def finiteSubsetIndex (k : ℕ) :
    powersetCard (Index (Fin n)) k ≃ powersetCard (Fin (n*2)) k where
  toFun s := ⟨s.val.map (pairIndex n).toEmbedding, by change (_ : Finset _).card = k; rw [Finset.card_map]; exact s.property⟩
  invFun s :=
    ⟨s.val.map (pairIndex n).symm.toEmbedding, by change (_ : Finset _).card = k; rw [Finset.card_map]; exact s.property⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv s := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Coordinate coefficients of genuine alternating covectors in paired real coordinates. -/
def encode (k : ℕ) : Alt k E ≃ₗ[ℂ] degree (P := Fin n) k :=
  (coeffEquiv (realFrame B)).trans
    ((LinearEquiv.funCongrLeft ℂ ℂ (finiteSubsetIndex (n := n) k)).trans (degreeEval k).symm)

theorem encode_apply (k : ℕ) (a : Alt k E) (s : Finset (Index (Fin n))) :
    (encode B k a).val s =
      if h : s.card = k then
        a (realFrame B ∘ (s.map (pairIndex n).toEmbedding).orderEmbOfFin (by
          rw [Finset.card_map,h]))
      else 0 := rfl

def leftCoordinate (i : Fin n) : E →L[ℝ] ℂ :=
  TorusLefschetzWedge.coordinate (realFrame B) (pairIndex n (i,false))

def rightCoordinate (i : Fin n) : E →L[ℝ] ℂ :=
  TorusLefschetzWedge.coordinate (realFrame B) (pairIndex n (i,true))

def holomorphicCoordinate (i : Fin n) : E →L[ℝ] ℂ :=
  ((B.coord i).restrictScalars ℝ).toContinuousLinearMap

theorem holomorphicCoordinate_apply (i : Fin n) (v : E) :
    holomorphicCoordinate B i v = B.repr v i := rfl

def conjugateCoordinate (i : Fin n) : E →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (holomorphicCoordinate B i)

theorem conjugateCoordinate_apply (i : Fin n) (v : E) :
    conjugateCoordinate B i v = star (B.repr v i) := rfl

theorem image_erase_pair (i : Fin n) (s : Finset (Index (Fin n))) :
    (erasePair i s).map (pairIndex n).toEmbedding =
      ((s.map (pairIndex n).toEmbedding).erase (pairIndex n (i,false))).erase
        (pairIndex n (i,true)) := by
  simp only [erasePair, Finset.map_erase, Equiv.toEmbedding_apply]

/-- The two coordinates of one pair are adjacent in the real basis; their insertion has positive sign. -/
theorem encode_single_pair (i : Fin n) (k : ℕ) (a : Alt k E) :
    (encode B (k+2) (leftWedge (leftCoordinate B i) (leftWedge (rightCoordinate B i) a))).val =
      upOne i (encode B k a).val := by
  classical
  funext s
  simp only [upOne_apply, encode_apply]
  by_cases hs : s.card = k+2
  · rw [dif_pos hs]
    let S := s.map (pairIndex n).toEmbedding
    have hS : S.card = k+2 := by simpa [S] using hs
    let f := S.orderEmbOfFin hS
    have hmem (j : Index (Fin n)) : pairIndex n j ∈ Set.range f ↔ j ∈ s := by
      rw [Finset.range_orderEmbOfFin]
      change pairIndex n j ∈ S ↔ j ∈ s
      simp [S, Finset.mem_map_equiv]
    change leftWedge (leftCoordinate B i) (leftWedge (rightCoordinate B i) a)
      (realFrame B ∘ f) = _
    by_cases h : full i s
    · have hleft := (hmem (i,false)).2 h.1
      have hright := (hmem (i,true)).2 h.2
      obtain ⟨t,ht,ht'⟩ :=
        exists_adjacent_ranks f f.strictMono hleft hright (pair_lt i) (pair_no_between i)
      have htcard : (erasePair i s).card = k := by
        rw [card_erasePair i s h, hs]
        omega
      simp only [if_pos h, dif_pos htcard, leftCoordinate, rightCoordinate]
      rw [leftWedge_pair_adjacent _ _ _ _ f f.injective t ht ht']
      obtain ⟨hc,hc'⟩ := removeAdjacent_eq_sorted S hS t
      have hset :
          (S.erase (f t.castSucc)).erase (f t.succ) =
            (erasePair i s).map (pairIndex n).toEmbedding := by
        rw [ht, ht', image_erase_pair]
      have he : removeAdjacent f t =
          ((erasePair i s).map (pairIndex n).toEmbedding).orderEmbOfFin
            (by rw [Finset.card_map, htcard]) := by
        rw [hc']
        have : (S.erase (f t.castSucc)).erase (f t.succ) =
            (erasePair i s).map (pairIndex n).toEmbedding := hset
        congr
      rw [he]
    · rw [if_neg h]
      by_cases hleft : (i,false) ∈ s
      · have hr : (i,true) ∉ s := fun hh => h ⟨hleft,hh⟩
        obtain ⟨t,ht⟩ := (hmem (i,false)).2 hleft
        rw [leftCoordinate, rightCoordinate, leftWedge_basis_at _ _ _ f f.injective t ht,
          leftWedge_basis_missing _ _ _]
        · exact _root_.smul_zero _
        · intro hh
          obtain ⟨u, hu⟩ := hh
          exact hr ((hmem (i,true)).1 ⟨t.succAbove u,hu⟩)
      · exact leftWedge_basis_missing _ _ _ f (fun h' => hleft ((hmem (i,false)).1 h'))
  · rw [dif_neg hs]
    by_cases h : full i s
    · rw [if_pos h, dif_neg]
      rw [card_erasePair i s h]
      have hh := card_insertPair i (erasePair i s) (empty_erasePair i s)
      rw [insert_erase_of_full i s h] at hh
      omega
    · rw [if_neg h]

open TorusLefschetzWedge

def encoded (k : ℕ) : Alt k E →ₗ[ℂ] Coeff (Fin n) :=
  (degree k).subtype.comp (encode B k).toLinearMap

theorem encoded_apply (k : ℕ) (a : Alt k E) : encoded B k a = (encode B k a).val := rfl

theorem encoded_wedgePairs (k : ℕ) (a : Alt k E) :
    encoded B (k+2) (wedgePairsCovector (leftCoordinate B) (rightCoordinate B) k a) =
      up (encoded B k a) := by
  simp only [wedgePairsCovector, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, leftWedgeCLM_apply, map_sum, encoded_apply,
    encode_single_pair, up]

def iterCov (k : ℕ) : (r : ℕ) → Alt k E →ₗ[ℂ] Alt (k+2*r) E
  | 0 => LinearMap.id
  | r+1 =>
    (wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r)).comp (iterCov k r)

theorem encoded_iterCov (k r : ℕ) (a : Alt k E) :
    encoded B (k+2*r) (iterCov B k r a) = (up^r) (encoded B k a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change encoded B (k+2*r+2)
      (wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r) (iterCov B k r a)) = _
    rw [encoded_wedgePairs, ih, pow_succ', Module.End.mul_apply]

theorem iterCov_bijective (k : ℕ) (hk : k ≤ n) :
    Function.Bijective (iterCov B k (n-k)) := by
  constructor
  · intro a b h
    have h' := congrArg (encoded B (k+2*(n-k))) h
    rw [encoded_iterCov, encoded_iterCov] at h'
    have hz : (up^(n-k)) (encoded B k a - encoded B k b) = 0 := by rw [map_sub, h', sub_self]
    have hd := pair_upPow_injective k (n-k) _ ((degree k).sub_mem
      (encode B k a).property (encode B k b).property) (by simp; omega) hz
    apply (encode B k).injective
    exact Subtype.ext (sub_eq_zero.1 hd)
  · intro a
    have hdim : k+2*(n-k) = Fintype.card (Fin n)*2-k := by simp; omega
    have hG : encoded B (k+2*(n-k)) a ∈ degree (Fintype.card (Fin n)*2-k) := by
      rw [← hdim]
      exact (encode B _ a).property
    have hB : k ≤ Fintype.card (Fin n) := by simpa using hk
    obtain ⟨f, hf⟩ := (upComplementEquiv (P := Fin n) k hB).surjective ⟨_,hG⟩
    refine ⟨(encode B k).symm f, (encode B (k+2*(n-k))).injective ?_⟩
    apply Subtype.ext
    change encoded B (k+2*(n-k)) (iterCov B k (n-k) ((encode B k).symm f)) =
      encoded B (k+2*(n-k)) a
    rw [encoded_iterCov, encoded_apply, LinearEquiv.apply_symm_apply]
    have hv := congrArg Subtype.val hf
    change (up ^ (Fintype.card (Fin n) - k)) f.val = encoded B (k+2*(n-k)) a at hv
    simpa only [Fintype.card_fin] using hv

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The iterated action on actual smooth de Rham cohomology of the frame Kähler class. -/
def iterCohom (k : ℕ) :
    (r : ℕ) → TorusDeRhamCohomology L k →ₗ[ℂ] TorusDeRhamCohomology L (k+2*r)
  | 0 => LinearMap.id
  | r+1 =>
    (cohomWedgePairs L (leftCoordinate B) (rightCoordinate B) (k+2*r)).comp (iterCohom k r)

theorem iterCohom_constant (k r : ℕ) (a : Alt k E) :
    iterCohom B L k r (torusDeRhamClass L k a) =
      torusDeRhamClass L (k+2*r) (iterCov B k r a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cohomWedgePairs L (leftCoordinate B) (rightCoordinate B) (k+2*r)
        (iterCohom B L k r (torusDeRhamClass L k a)) =
      torusDeRhamClass L (k+2*r+2)
        (wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r) (iterCov B k r a))
    rw [ih, cohomWedgePairs_constant]

theorem torusHardLefschetz_bijective (k : ℕ) (hk : k ≤ n) :
    Function.Bijective (iterCohom B L k (n-k)) := by
  let ek := torusDeRhamEquiv L k
  let el := torusDeRhamEquiv L (k+2*(n-k))
  have h : (⇑(iterCohom B L k (n-k))) = el ∘ iterCov B k (n-k) ∘ ek.symm := by
    funext a
    obtain ⟨c,rfl⟩ := ek.surjective a
    change iterCohom B L k (n-k) (ek c) = el (iterCov B k (n-k) (ek.symm (ek c)))
    rw [LinearEquiv.symm_apply_apply]
    simpa only [ek, el, torusDeRhamEquiv_apply] using iterCohom_constant B L k (n-k) c
  rw [h]
  exact el.bijective.comp ((iterCov_bijective B k hk).comp ek.symm.bijective)

/-- Hard Lefschetz on the compact complex torus with the flat metric of the chosen complex frame. -/
def torusHardLefschetz (k : ℕ) (hk : k ≤ n) :
    TorusDeRhamCohomology L k ≃ₗ[ℂ] TorusDeRhamCohomology L (k+2*(n-k)) :=
  LinearEquiv.ofBijective (iterCohom B L k (n-k)) (torusHardLefschetz_bijective B L k hk)

end
end TorusLefschetz

namespace TorusLefschetz

open TruthMines.Core.Geometry.Hodge TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols TorusHodge.Spectral
open TorusLefschetzWedge TorusLefschetzPairSign TorusLefschetzFrame
open Module
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)

def unitCov : Alt 0 E := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)

/-- The real-valued Kähler two-covector of the Hermitian metric of the chosen complex frame. -/
def flatOmega : Alt 2 E :=
  wedgePairsCovector (leftCoordinate B) (rightCoordinate B) 0 unitCov

/-- The associated translation-invariant Kähler form on the torus. -/
def flatForm (L : Submodule ℤ E) [DiscreteTopology L] : TorusSmoothForm L 2 :=
  TorusSmoothForm.constant L 2 (flatOmega B)

/-- The invariant Kähler form is closed. -/
theorem flatForm_closed (L : Submodule ℤ E) [DiscreteTopology L] :
    TorusSmoothForm.exteriorD L 2 (flatForm B L) = 0 :=
  TorusSmoothForm.exteriorD_constant L (flatOmega B)

theorem leftCoordinate_apply (i : Fin n) (v : E) :
    leftCoordinate B i v = Complex.ofReal ((B.repr v i).re) := by
  change Complex.ofReal ((realFrame B).repr v (pairIndex n (i,false))) = _
  rw [realFrame_repr_false]

theorem rightCoordinate_apply (i : Fin n) (v : E) :
    rightCoordinate B i v = Complex.ofReal ((B.repr v i).im) := by
  change Complex.ofReal ((realFrame B).repr v (pairIndex n (i,true))) = _
  rw [realFrame_repr_true]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem leftWedge_unit (ξ : E →L[ℝ] ℂ) (v : Fin 1 → E) :
    leftWedge ξ unitCov v = ξ (v 0) := by
  rw [leftWedge_apply, Fin.sum_univ_one]
  simp [unitCov]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem leftWedge_pair_unit (ξ η : E →L[ℝ] ℂ) (v : Fin 2 → E) :
    leftWedge ξ (leftWedge η unitCov) v = ξ (v 0) * η (v 1) - ξ (v 1) * η (v 0) := by
  rw [leftWedge_apply, Fin.sum_univ_two]
  simp only [leftWedge_unit, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul, sub_eq_add_neg]
  rfl

/-- The two-form is the sum of real and imaginary coordinate wedges. -/
theorem flatOmega_eval (v : Fin 2 → E) :
    flatOmega B v = Complex.ofReal (∑ i : Fin n,
      ((B.repr (v 0) i).re * (B.repr (v 1) i).im -
      (B.repr (v 1) i).re * (B.repr (v 0) i).im)) := by
  unfold flatOmega wedgePairsCovector
  simp only [LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, leftWedgeCLM_apply, ContinuousAlternatingMap.sum_apply,
    Complex.ofReal_sum]
  congr 1
  funext i
  change leftWedge (leftCoordinate B i) (leftWedge (rightCoordinate B i) unitCov) v = _
  rw [leftWedge_pair_unit, leftCoordinate_apply, leftCoordinate_apply, rightCoordinate_apply,
    rightCoordinate_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]

/-- The two-form, although complex-valued in the de Rham complex, is real. -/
theorem flatOmega_real (v : Fin 2 → E) : (flatOmega B v).im = 0 := by
  rw [flatOmega_eval, Complex.ofReal_im]

private theorem complexFrame_I (v : E) (i : Fin n) :
    B.repr (Complex.I • v) i = Complex.I * (B.repr v i) := by
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The Kähler form evaluated on a complex tangent line gives its squared Hermitian length. -/
theorem flatOmega_eval_complexLine (v : E) :
    flatOmega B ![v, Complex.I • v] =
      Complex.ofReal (∑ i : Fin n, Complex.normSq (B.repr v i)) := by
  rw [flatOmega_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    complexFrame_I, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub, Complex.normSq_apply]
  ring

/-- The Kähler form is positive on nonzero complex tangent lines. -/
theorem flatOmega_positive (v : E) (hv : v ≠ 0) :
    0 < (flatOmega B ![v, Complex.I • v]).re := by
  rw [flatOmega_eval_complexLine, Complex.ofReal_re]
  classical
  have hh : ∃ i : Fin n, B.repr v i ≠ 0 := by
    by_contra! h
    apply hv
    apply B.repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hh
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i,
    Complex.normSq_pos.mpr hi⟩

/-- The Kähler form has Hodge type (1, 1), in the existing slot-weight convention. -/
theorem flatOmega_type11 :
    K (flatOmega B) = weight 2 1 • flatOmega B := by
  have hw : weight 2 1 = 0 := by norm_num [weight]
  rw [hw, zero_smul ℂ (flatOmega B)]
  ext v
  change (K (flatOmega B)) v = (0 : ℂ)
  rw [K_apply, Fin.sum_univ_two, flatOmega_eval,
    flatOmega_eval, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Slots.J_apply,
    complexFrame_I, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub]
  rw [← Complex.ofReal_zero]
  congr 1
  exact Finset.sum_eq_zero (fun i _ => by ring)

open ContinuousAlternatingMap

variable {k : ℕ}

theorem flatWedgeCovector_shuffle (a : Alt k E) (v : Fin (k+2) → E) :
    wedgePairsCovector (leftCoordinate B) (rightCoordinate B) k a v =
      ∑ i : Fin (k+1), ∑ j ≥ i, (-1 : ℤ) ^ (i+j : ℕ) •
        (flatOmega B ![v i.castSucc, v j.succ] * a (j.removeNth (i.castSucc.removeNth v))) := by
  classical
  conv_lhs =>
    simp only [wedgePairsCovector, LinearMap.sum_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, leftWedgeCLM_apply, ContinuousAlternatingMap.sum_apply,
      leftWedge_pair_shuffle]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.smul_sum, ← Finset.sum_mul]
  congr 2
  simp only [flatOmega, wedgePairsCovector, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, leftWedgeCLM_apply, ContinuousAlternatingMap.sum_apply,
    leftWedge_pair_unit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

variable (L : Submodule ℤ E) [DiscreteTopology L]

private theorem lift_finset_sum {ι : Type*} (s : Finset ι) (q : ι → TorusSmoothForm L k) :
    (∑ i ∈ s, q i).lift = ∑ i ∈ s, (q i).lift := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, TorusSmoothForm.lift_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TorusSmoothForm.lift_add, ih]

theorem flatWedgeSmooth_lift (a : TorusSmoothForm L k) (x : E) :
    (wedgePairs L (leftCoordinate B) (rightCoordinate B) k a).lift x =
      wedgePairsCovector (leftCoordinate B) (rightCoordinate B) k (a.lift x) := by
  simp only [wedgePairs, wedgePairsCovector, LinearMap.sum_apply, lift_finset_sum, Finset.sum_apply,
    wedgePairForms, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, leftWedgeCLM_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (wedgeOneForm L (leftCoordinate B i) (wedgeOneForm L (rightCoordinate B i) a)).lift x = _
  rw [lift_wedgeOneForm, lift_wedgeOneForm]

/-- The descended smooth operator is pointwise the ordinary shuffle product with the flat Kähler form. -/
theorem flatWedgeSmooth_eval (a : TorusSmoothForm L k) (x : E) (v : Fin (k+2) → E) :
    (wedgePairs L (leftCoordinate B) (rightCoordinate B) k a).lift x v =
      ∑ i : Fin (k+1), ∑ j ≥ i, (-1 : ℤ) ^ (i+j : ℕ) •
        ((flatForm B L).lift x ![v i.castSucc, v j.succ] * a.lift x (j.removeNth (i.castSucc.removeNth v))) := by
  rw [flatWedgeSmooth_lift B L a x]
  simp only [flatForm, TorusSmoothForm.lift_constant]
  exact flatWedgeCovector_shuffle B (a.lift x) v

end
end TorusLefschetz

namespace TorusLefschetz

open TruthMines.Core.Geometry.Hodge TruthMines.Core.Geometry.Hodge.TorusHodge
open TorusLefschetzWedge
open Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

/-- The Kähler two-form of an orthonormal frame is the imaginary part of the given complex inner product. -/
theorem flatOmega_orthonormal_apply (b : OrthonormalBasis (Fin n) ℂ E) (v : Fin 2 → E) :
    flatOmega b.toBasis v = Complex.ofReal (inner ℂ (v 0) (v 1)).im := by
  rw [flatOmega_eval, ← b.repr.inner_map_map (v 0) (v 1), PiLp.inner_apply]
  change _ = Complex.ofReal (Complex.imCLM (∑ i : Fin n, inner ℂ (b.repr (v 0) i) (b.repr (v 1) i)))
  simp only [map_sum, Complex.imCLM_apply, b.coe_toBasis_repr_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  change _ = (b.repr (v 1) i * (starRingEnd ℂ) (b.repr (v 0) i)).im
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

section BasisIndependence

variable (b c : OrthonormalBasis (Fin n) ℂ E)

theorem flatOmega_orthonormal_congr : flatOmega b.toBasis = flatOmega c.toBasis := by
  ext v
  rw [flatOmega_orthonormal_apply, flatOmega_orthonormal_apply]

theorem iterCov_orthonormal_congr (k r : ℕ) :
    iterCov b.toBasis k r = iterCov c.toBasis k r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply LinearMap.ext
    intro a
    change wedgePairsCovector (leftCoordinate b.toBasis) (rightCoordinate b.toBasis) (k+2*r)
        (iterCov b.toBasis k r a) =
      wedgePairsCovector (leftCoordinate c.toBasis) (rightCoordinate c.toBasis) (k+2*r)
        (iterCov c.toBasis k r a)
    rw [ih]
    ext v
    rw [flatWedgeCovector_shuffle, flatWedgeCovector_shuffle, flatOmega_orthonormal_congr]

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The action of the flat Kähler class is independent of the choice of orthonormal frame. -/
theorem iterCohom_orthonormal_congr (k r : ℕ) :
    iterCohom b.toBasis L k r = iterCohom c.toBasis L k r := by
  apply LinearMap.ext
  intro q
  obtain ⟨a, ha⟩ := (torusDeRhamEquiv L k).surjective q
  have ha' : torusDeRhamClass L k a = q := by simpa only [torusDeRhamEquiv_apply] using ha
  rw [← ha', iterCohom_constant, iterCohom_constant, iterCov_orthonormal_congr]

end BasisIndependence

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℂ E]

/-- The de Rham class of the Kähler form of a specified flat Hermitian metric. -/
def innerProductFlatKahlerClass : TorusDeRhamCohomology L 2 :=
  torusDeRhamClass L 2 (flatOmega (stdOrthonormalBasis ℂ E).toBasis)

/-- Hard Lefschetz for every flat Hermitian metric on a compact complex torus. -/
def innerProductLefschetz (k : ℕ) (hk : k ≤ finrank ℂ E) :
    TorusDeRhamCohomology L k ≃ₗ[ℂ] TorusDeRhamCohomology L (k+2*(finrank ℂ E-k)) :=
  torusHardLefschetz (stdOrthonormalBasis ℂ E).toBasis L k hk

/-- The forward Hard Lefschetz map is the stated power of smooth Kähler-form multiplication. -/
theorem innerProductLefschetz_apply (k : ℕ) (hk : k ≤ finrank ℂ E)
    (c : TorusDeRhamCohomology L k) :
    innerProductLefschetz L k hk c =
      iterCohom (stdOrthonormalBasis ℂ E).toBasis L k (finrank ℂ E-k) c := by
  simp only [innerProductLefschetz, torusHardLefschetz, LinearEquiv.ofBijective_apply]

/-- The invariant representative of the Kähler class is the imaginary part of the metric. -/
theorem innerProductFlatKahlerRepresentative_eval (u v : E) :
    ((torusDeRhamEquiv L 2).symm (innerProductFlatKahlerClass L)) ![u,v] =
      Complex.ofReal ((inner ℂ u v).im) := by
  rw [innerProductFlatKahlerClass, ← torusDeRhamEquiv_apply,
    LinearEquiv.symm_apply_apply, flatOmega_orthonormal_apply]
  rfl

theorem innerProductFlatKahlerClass_eq_first_wedge :
    innerProductFlatKahlerClass L =
      iterCohom (stdOrthonormalBasis ℂ E).toBasis L 0 1 (torusDeRhamClass L 0 unitCov) :=
  (iterCohom_constant (stdOrthonormalBasis ℂ E).toBasis L 0 1 unitCov).symm

end
end TorusLefschetz

end TruthMines.Core.Geometry.Hodge
