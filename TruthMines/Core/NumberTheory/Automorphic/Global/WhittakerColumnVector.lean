/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.AdelicColumnFourier
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerColumnStep
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The genuine additive adelic vector behind a unipotent column

The usual dual rational vector space and the literal canonical phase are
identified with the same normalized quotient that occurs in the parabolic
Whittaker integrals.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix MeasureTheory NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]

/-- Root indices in one column are exactly its preceding row indices. -/
def columnIndexEquiv (hrn : r < n) : PatternUnipotent.Index (singleColumn n r) ≃ Fin r where
  toFun e := ⟨e.val.1.val, by
    obtain ⟨hi, hj⟩ := (singleColumn_lt r e.val.1 e.val.2).mp e.property
    change e.val.1.val < e.val.2.val at hi
    omega⟩
  invFun i := ⟨(Fin.castLE (Nat.le_of_lt hrn) i, ⟨r, hrn⟩), by
    apply (singleColumn_lt _ _ _).mpr
    exact ⟨i.isLt, rfl⟩⟩
  left_inv e := by
    apply Subtype.ext
    refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
    exact ((singleColumn_lt r e.val.1 e.val.2).mp e.property).2.symm
  right_inv i := Fin.ext rfl

/-- Insert an additive vector into the actual unipotent matrix column. -/
def columnVector {R : Type*} [CommRing R] (hrn : r < n) (v : Fin r → R) :
    (singleColumn n r).grp R :=
  PatternUnipotent.grpOfCoords _ (v ∘ columnIndexEquiv hrn)

theorem columnVector_entry {R : Type*} [CommRing R] (hrn : r < n)
    (v : Fin r → R) (i : Fin r) :
    (columnVector hrn v).val (Fin.castLE (Nat.le_of_lt hrn) i) ⟨r, hrn⟩ = v i := by
  change (PatternUnipotent.grpOfCoords (singleColumn n r) (v ∘ columnIndexEquiv hrn)).val _ _ = _
  rw [PatternUnipotent.grpOfCoords_apply_of_lt]
  · rfl
  · exact (singleColumn_lt r _ _).mpr ⟨i.isLt, rfl⟩

theorem columnVector_add {R : Type*} [CommRing R] (hrn : r < n) (v w : Fin r → R) :
    columnVector hrn (v + w) = columnVector hrn v * columnVector hrn w := by
  apply Subtype.ext
  apply Units.ext
  let p := singleColumn n r
  refine (columnVector hrn (v + w)).property.ext_mat
    ((columnVector hrn v).property.mul (columnVector hrn w).property) ?_
  intro i j hij
  let k : Fin r := columnIndexEquiv hrn ⟨(i,j), hij⟩
  have hi : Fin.castLE (Nat.le_of_lt hrn) k = i := Fin.ext rfl
  have hj : j = (⟨r, hrn⟩ : Fin n) := Fin.ext ((singleColumn_lt r i j).mp hij).2
  change (columnVector hrn (v + w)).val i j =
    ((columnVector hrn v).val.val * (columnVector hrn w).val.val) i j
  rw [(columnVector hrn v).property.mul_apply_of_lt (columnVector hrn w).property hij]
  have hbetween : p.between i j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := (p.mem_between i j t).mp ht
    have h1 := ((singleColumn_lt r i t).mp ht₁).2
    have h2 := (singleColumn_lt r t j).mp ht₂
    have h3 : t.val < j.val := h2.1
    omega
  rw [hbetween, Finset.sum_empty, add_zero, ← hi, hj]
  simp only [columnVector_entry, Pi.add_apply]

theorem columnVector_map {R S : Type*} [CommRing R] [CommRing S]
    (hrn : r < n) (f : R →+* S) (v : Fin r → R) :
    Gn.map f (columnVector hrn v).val = (columnVector hrn (f ∘ v)).val := by
  apply GeneralLinearGroup.ext
  intro i j
  by_cases h : (singleColumn n r).lt i j
  · let k : Fin r := columnIndexEquiv hrn ⟨(i,j), h⟩
    have hi : Fin.castLE (Nat.le_of_lt hrn) k = i := Fin.ext rfl
    have hj : j = (⟨r, hrn⟩ : Fin n) := Fin.ext ((singleColumn_lt r i j).mp h).2
    change f ((columnVector hrn v).val i j) = (columnVector hrn (f ∘ v)).val i j
    rw [← hi, hj, columnVector_entry, columnVector_entry]
    rfl
  · change f ((columnVector hrn v).val i j) = (columnVector hrn (f ∘ v)).val i j
    rw [(columnVector hrn v).property h, (columnVector hrn (f ∘ v)).property h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The true product-vector homeomorphism, with no basis choice beyond the
labeling of the rows. -/
def columnVectorHomeomorph (hrn : r < n) :
    (Fin r → Adele K) ≃ₜ (singleColumn n r).grp (Adele K) :=
  ((Homeomorph.piCongrLeft (Y := fun _ => Adele K) (columnIndexEquiv hrn)).symm).trans
    (PatternUnipotent.homeomorphCoords (singleColumn n r) K).symm

@[simp] theorem columnVectorHomeomorph_apply (hrn : r < n) (v : Fin r → Adele K) :
    columnVectorHomeomorph hrn v = columnVector hrn v := rfl

theorem measurePreserving_columnVectorHomeomorph (hrn : r < n) :
    MeasurePreserving (columnVectorHomeomorph hrn)
      (Measure.pi fun _ : Fin r => Adele.dx K)
      (PatternUnipotent.adelicHaar (singleColumn n r) K) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin r => Adele K) (columnIndexEquiv hrn)
  have he := (measurePreserving_piCongrLeft (fun _ : Fin r => Adele.dx K)
    (columnIndexEquiv hrn)).symm e
  exact (PatternUnipotent.measurePreserving_homeomorphCoords_symm (singleColumn n r) K).comp he

theorem columnVectorHomeomorph_image_domain (hrn : r < n) (s : Set (Adele K)) :
    columnVectorHomeomorph hrn '' (Set.pi Set.univ fun _ : Fin r => s) =
      PatternUnipotent.domainOfSet (singleColumn n r) s := by
  let e := columnVectorHomeomorph (K := K) hrn
  rw [← e.image_preimage (PatternUnipotent.domainOfSet (singleColumn n r) s)]
  congr 1
  ext v
  change (∀ i : Fin r, i ∈ Set.univ → v i ∈ s) ↔
    ∀ i : PatternUnipotent.Index (singleColumn n r), i ∈ Set.univ →
      (PatternUnipotent.homeomorphCoords (singleColumn n r) K) (e v) i ∈ s
  have he (i : PatternUnipotent.Index (singleColumn n r)) :
      (PatternUnipotent.homeomorphCoords (singleColumn n r) K) (e v) i =
        v (columnIndexEquiv hrn i) := by
    change (PatternUnipotent.homeomorphCoords (singleColumn n r) K)
      ((PatternUnipotent.homeomorphCoords (singleColumn n r) K).symm
        (v ∘ columnIndexEquiv hrn)) i = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  simp only [Set.mem_univ, true_implies, he]
  exact ⟨fun h i => h _, fun h i => by
    obtain ⟨j, rfl⟩ := (columnIndexEquiv hrn).surjective i
    exact h j⟩

theorem setIntegral_columnVector (hrn : r < n) (s : Set (Adele K))
    (f : (singleColumn n r).grp (Adele K) → ℂ) :
    (∫ u in PatternUnipotent.domainOfSet (singleColumn n r) s,
        f u ∂PatternUnipotent.adelicHaar (singleColumn n r) K) =
      ∫ v in Set.pi Set.univ (fun _ : Fin r => s),
        f (columnVector hrn v) ∂(Measure.pi fun _ : Fin r => Adele.dx K) := by
  let e := columnVectorHomeomorph (K := K) hrn
  rw [← columnVectorHomeomorph_image_domain hrn s]
  have hp := (measurePreserving_columnVectorHomeomorph (K := K) hrn).restrict_image_emb
    e.toMeasurableEquiv.measurableEmbedding (Set.pi Set.univ fun _ : Fin r => s)
  exact (hp.integral_comp e.toMeasurableEquiv.measurableEmbedding f).symm

/-- The final coordinate of a nonempty column is the simple root selected
by the actual global character. -/
def columnLast (r : ℕ) (hr : 1 ≤ r) : Fin r := ⟨r - 1, by omega⟩

theorem singleColumnPhase_columnVector (hrn : r < n) (hr : 1 ≤ r) (x : Fin r → Adele K) :
    ((singleColumnPhase n r K (columnVector hrn x))⁻¹ : ℂˣ).val =
      tupleFrequency (-(Pi.single (columnLast r hr) 1 : Fin r → K)) x := by
  rw [show -(Pi.single (columnLast r hr) 1 : Fin r → K) =
    Pi.single (columnLast r hr) (-1) by
      ext j
      by_cases hj : j = columnLast r hr <;> simp [hj]]
  have hfreq : tupleFrequency (Pi.single (columnLast r hr) (-1 : K)) x =
      Adele.psi (-x (columnLast r hr)) := by
    change Adele.psi (∑ j, algebraMap K (Adele K)
      ((Pi.single (columnLast r hr) (-1) : Fin r → K) j) * x j) = _
    congr 1
    rw [Finset.sum_eq_single (columnLast r hr)]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
    · simp
  rw [hfreq]
  change ((globalGenericChar n K
    (Subgroup.inclusion (singleColumn_le_full n r (Adele K)) (columnVector hrn x)))⁻¹ : ℂˣ).val =
      Adele.psi (-x (columnLast r hr))
  rw [globalGenericChar_inv_val]
  congr 2
  unfold globalSimpleRootSum
  let i0 : Fin (n - 1) := ⟨r - 1, by omega⟩
  rw [Finset.sum_eq_single i0 _ (by simp)]
  · change (columnVector hrn x).val ⟨i0.val, _⟩ ⟨i0.val + 1, _⟩ = _
    have hi : (⟨i0.val, by omega⟩ : Fin n) =
      Fin.castLE (Nat.le_of_lt hrn) (columnLast r hr) := Fin.ext rfl
    have hj : (⟨i0.val + 1, by omega⟩ : Fin n) = ⟨r, hrn⟩ := by
      apply Fin.ext
      change r - 1 + 1 = r
      omega
    rw [hi, hj, columnVector_entry]
  · intro i _ hi
    change (columnVector hrn x).val ⟨i.val, _⟩ ⟨i.val + 1, _⟩ = 0
    have hlt : ¬ (singleColumn n r).lt (⟨i.val, by omega⟩ : Fin n)
        ⟨i.val + 1, by omega⟩ := by
      intro h
      apply hi
      apply Fin.ext
      have he : i.val + 1 = r := ((singleColumn_lt r _ _).mp h).2
      change i.val = r - 1
      omega
    rw [(columnVector hrn x).property hlt, Matrix.one_apply_ne]
    intro he
    have eh := congrArg Fin.val he
    change i.val = i.val + 1 at eh
    omega

end TruthMines.Core.NumberTheory.Automorphic.Global
