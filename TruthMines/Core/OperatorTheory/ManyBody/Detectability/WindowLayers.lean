module

public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.ProjectionEnergy
public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.WindowKernels

/-!
# Genuine spin-chain Hamiltonian layers

Both short-range fine layers and the two staggered window layers use the same physical spin
matrices. The polynomial acts on the fine pass and preserves the product of coarse layers.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody

namespace Detectability.Internal.Layers

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Classical
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.WindowKernels Detectability.Internal.Words Detectability.Internal.Windows Detectability.Internal.Energy

variable {n : ℕ} {d : Fin n → ℕ}

def internalBonds (n q off b : ℕ) : Finset ℕ :=
  (Finset.range (n-1)).filter (fun i => bondSites n i ⊆ windowSites n q off b)

/-- The supported orthogonal projector onto the simultaneous kernels of all
nearest-neighbor penalties internal to a clipped window. -/
noncomputable def windowProjector (q off b : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) : SpinOp d :=
  physicalBlockAllowed (windowSites n q off b) (fun x => ⟨0, hd x.1⟩)
    (internalBonds n q off b) Q (fun i _ => hQ i)

theorem windowProjector_supported (q off b : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) :
    SupportedOn (windowSites n q off b) (windowProjector q off b Q hQ hd) :=
  physicalBlockAllowed_supported _ _ _ _ _

theorem windowProjector_projection (q off b : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) :
    IsStarProjection (windowProjector q off b Q hQ hd) :=
  ⟨physicalBlockAllowed_idempotent _ _ _ _ _,
    (physicalBlockAllowed_hermitian _ _ _ _ _).isSelfAdjoint⟩

noncomputable def windowLayer (q off : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) : List (SpinOp d) :=
  (windowIndices n q off).toList.map (fun b => windowProjector q off b Q hQ hd)

theorem windowLayer_proj (q off : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    {P : SpinOp d} (hP : P ∈ windowLayer q off Q hQ hd) :
    IsStarProjection P := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hP
  exact windowProjector_projection q off b Q hQ hd

theorem windowLayer_commutes (q off : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    {P R : SpinOp d} (hP : P ∈ windowLayer q off Q hQ hd)
    (hR : R ∈ windowLayer q off Q hQ hd) :
    Commute P R := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hP
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hR
  by_cases hbc : b = c
  · subst c; exact Commute.refl _
  · exact (windowProjector_supported q off b Q hQ hd).commute
      (windowProjector_supported q off c Q hQ hd) (window_disjoint n q off hbc)

theorem windowLayer_product_proj (q off : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) :
    IsStarProjection (windowLayer q off Q hQ hd).prod :=
  isStarProjection_prod _ (fun _ => windowLayer_proj q off Q hQ hd)
    (fun _ hP _ hR => windowLayer_commutes q off Q hQ hd hP hR)

theorem absorb_word_of_mem {M : Type*} [Monoid M] (R : M) (P : ℕ → M)
    (xs : List ℕ) {b : ℕ} (hb : b ∈ xs) (hR : R*P b=P b)
    (hc : ∀ c ∈ xs, c ≠ b → Commute R (P c)) :
    R * word P xs = word P xs := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    change R * (P x * word P xs) = P x * word P xs
    by_cases he : x=b
    · subst x
      rw [← mul_assoc, hR]
    · have htail : b ∈ xs := by simpa [Ne.symm he] using hb
      have hx := hc x (by simp) he
      rw [← mul_assoc, hx.eq, mul_assoc, ih htail (fun j hj => hc j (by simp [hj]))]

theorem windowLayer_absorbs_internal (q off i : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (hi : i+1<n) (he : windowNumber q off i = windowNumber q off (i+1)) :
    (1-Q i)*(windowLayer q off Q hQ hd).prod = (windowLayer q off Q hQ hd).prod ∧
      (windowLayer q off Q hQ hd).prod*(1-Q i) = (windowLayer q off Q hQ hd).prod := by
  obtain ⟨b, hb, hsubset⟩ := internal_bond_in_window n q off i hi he
  have hvalid : i ∈ internalBonds n q off b :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsubset⟩
  have hsupport (j : ℕ) (hj : j ∈ internalBonds n q off b) :
      SupportedOn (windowSites n q off b) (Q j) :=
    (hs j).mono (Finset.mem_filter.mp hj).2
  have hlocal : (1-Q i)*windowProjector q off b Q hQ hd = windowProjector q off b Q hQ hd :=
    (physicalBlockAbsorbs _ _ _ Q hsupport (fun j _ => hQ j) (fun j _ => hiQ j) hvalid).1
  have hcomm (c : ℕ) (hbc : c ≠ b) : Commute (1-Q i) (windowProjector q off c Q hQ hd) := by
    have h := (hsupport i hvalid).commute (windowProjector_supported q off c Q hQ hd)
      (window_disjoint n q off hbc.symm)
    change (1-Q i)*windowProjector q off c Q hQ hd =
      windowProjector q off c Q hQ hd*(1-Q i)
    rw [sub_mul, mul_sub, one_mul, mul_one, h.eq]
  have hleft := absorb_word_of_mem (1-Q i) (fun c => windowProjector q off c Q hQ hd)
    (windowIndices n q off).toList (Finset.mem_toList.mpr hb) hlocal (fun c _ hc => hcomm c hc)
  change (1-Q i)*(windowLayer q off Q hQ hd).prod = (windowLayer q off Q hQ hd).prod at hleft
  refine ⟨hleft, ?_⟩
  have hp := (windowLayer_product_proj q off Q hQ hd).isSelfAdjoint.star_eq
  have hstar : star (1-Q i) = 1-Q i := by
    rw [star_sub, star_one, (hQ i).isHermitian.isSelfAdjoint.star_eq]
  simpa only [star_mul, hp, hstar] using congrArg star hleft

end Detectability.Internal.Layers

namespace Detectability.Internal.Layers

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Classical
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Words Detectability.Internal.Windows Detectability.Internal.Energy
open Detectability.Internal.Filters Detectability.Internal.FilteredSandwich

variable {n : ℕ} {d : Fin n → ℕ}

def bondsByParity (n r : ℕ) : List ℕ :=
  (List.range (n-1)).filter (fun i => i%2 == r)

theorem mem_bondsByParity {n r i : ℕ} (hi : i ∈ bondsByParity n r) : i%2=r := by
  simp [bondsByParity] at hi
  exact hi.2

theorem complement_supported (Q : ℕ → SpinOp d)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (i : ℕ) :
    SupportedOn (bondSites n i) (1-Q i) := by
  have h1 : SupportedOn (bondSites n i) (1 : SpinOp d) := ⟨1, (spinLift_one _).symm⟩
  simpa only [sub_eq_add_neg, neg_smul, one_smul] using supportedOn_add h1 (supportedOn_smul (hs i) (-1))

/-- The actual staggered block projections have the exact Chebyshev sandwich
on the physical fine-chain pass. No compatibility hypothesis on abstract block factors is needed. -/
theorem physical_staggered_chebyshev (q : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (hout : ∀ i, n ≤ i+1 → Q i=0) {h : ℝ} (hh : 0 < h) (hle : h ≤ 1) :
    let L := (windowLayer q q Q hQ hd).prod
    let R := (windowLayer q 0 Q hQ hd).prod
    let P : ℕ → SpinOp d := fun i => 1-Q i
    let O := word P (bondsByParity n 0)
    let E := word P (bondsByParity n 1)
    L * cfc (windowFilter (q/2) h).eval (O*E*O) * R = L*R := by
  dsimp only
  let P : ℕ → SpinOp d := fun i => 1-Q i
  let L := (windowLayer q q Q hQ hd).prod
  let R := (windowLayer q 0 Q hQ hd).prod
  have hP (i : ℕ) : IsStarProjection (P i) := by
    have hQi : IsStarProjection (Q i) := ⟨hiQ i, (hQ i).isHermitian.isSelfAdjoint⟩
    exact hQi.one_sub
  have hPs (i : ℕ) : SupportedOn (bondSites n i) (P i) := complement_supported Q hs i
  have hLayerProj (r : ℕ) (hr : r%2=r) : IsStarProjection (word P (bondsByParity n r)) := by
    apply isStarProjection_prod
    · intro A hA
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
      exact hP i
    · intro A hA B hB
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      exact native_layer_commutes P _ hPs r (fun _ hi' => (mem_bondsByParity hi').trans hr.symm) i hi j hj
  have hL (i : ℕ) (hi : evenBlockSeam q i = false) : L*P i=L := by
    by_cases hv : i+1<n
    · have hw : windowNumber q q i=windowNumber q q (i+1) := by
        by_contra hne
        have he := (shifted_seam_iff q i).mpr hne
        rw [hi] at he
        contradiction
      exact (windowLayer_absorbs_internal q q i Q hQ hd hs hiQ hv hw).2
    · have hz := hout i (by omega)
      simp [L,P,hz]
  have hR (i : ℕ) (hi : oddBlockSeam q i = false) : P i*R=R := by
    by_cases hv : i+1<n
    · have hw : windowNumber q 0 i=windowNumber q 0 (i+1) := by
        by_contra hne
        have he := (ordinary_seam_iff q i).mpr hne
        rw [hi] at he
        contradiction
      exact (windowLayer_absorbs_internal q 0 i Q hQ hd hs hiQ hv hw).1
    · have hz := hout i (by omega)
      simp [R,P,hz]
  have hH : (word P (bondsByParity n 0) * word P (bondsByParity n 1) *
      word P (bondsByParity n 0)).IsHermitian := by
    have hO := (hLayerProj 0 (by decide)).isSelfAdjoint.star_eq
    have hE := (hLayerProj 1 (by decide)).isSelfAdjoint.star_eq
    change star (_ * _ * _) = _
    rw [star_mul, star_mul, hO, hE, mul_assoc]
  exact native_chebyshev_sandwich P L R q (q/2) (by omega) _ _ hh hle hPs
    (fun _ => mem_bondsByParity) (fun _ => mem_bondsByParity)
    (fun i _ => (hP i).isIdempotentElem) hL hR hH

end Detectability.Internal.Layers

namespace Detectability.Internal.FineChain

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Classical
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Words Detectability.Internal.Energy Detectability.Internal.Layers

variable {n : ℕ} {d : Fin n → ℕ}

def bondNeighbors (i j : ℕ) : Bool := decide (i+1=j ∨ j+1=i)

theorem neighbor_mem_two {i j : ℕ} (h : bondNeighbors i j=true) :
    j ∈ ({i-1,i+1} : Finset ℕ) := by
  simp only [bondNeighbors, decide_eq_true_eq] at h
  rcases h with hz | hz
  · simp [← hz]
  · have hji : j=i-1 := by omega
    simp [hji]

theorem neighbor_swap {i j : ℕ} (h : bondNeighbors i j=true) : bondNeighbors j i=true := by
  simpa only [bondNeighbors, decide_eq_true_eq, or_comm] using h

theorem parity_nodup (n r : ℕ) : (bondsByParity n r).Nodup :=
  List.nodup_range.filter _

theorem bonds_at_most_two (i : ℕ) (xs : List ℕ) (h : xs.Nodup) :
    hits (bondNeighbors i) xs ≤ 2 := by
  rw [hits, ← List.toFinset_card_of_nodup (h.filter _)]
  apply (Finset.card_le_card (t := {i-1,i+1}) ?_).trans Finset.card_le_two
  intro j hj
  exact neighbor_mem_two (List.mem_filter.mp (List.mem_toFinset.mp hj)).2

theorem bonds_column_degree (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, if bondNeighbors i j then (1 : ℕ) else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply (Finset.card_le_card (t := {j-1,j+1}) ?_).trans Finset.card_le_two
  intro i hi
  exact neighbor_mem_two (neighbor_swap (Finset.mem_filter.mp hi).2)

theorem advance_eq_word_mul (P : ℕ → SpinOp d) (xs : List ℕ) (X : SpinOp d)
    (hc : ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j)) :
    advance P xs X = word P xs * X := by
  induction xs generalizing X with
  | nil => simp [advance]
  | cons i is ih =>
    rw [advance, ih _ (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb])), word_cons]
    have h := commute_word P (P i) is (fun b hb => hc i (by simp) b (by simp [hb]))
    rw [← mul_assoc, ← h.eq]

/-- The degree-two estimate, now on the physical even and odd bond layers,
using the same fine pass as in the Chebyshev sandwich. -/
theorem physical_fine_energy (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hiQ : ∀ i, Q i*Q i=Q i)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) :
    let P : ℕ → SpinOp d := fun i => 1-Q i
    let O := bondsByParity n 0
    let E := bondsByParity n 1
    let D := word P E * word P O
    star D * ((∑ i ∈ O.toFinset, Q i) + (E.map Q).sum) * D
      ≤ (4 : ℕ) • (1-star D*D) := by
  dsimp only
  let P : ℕ → SpinOp d := fun i => 1-Q i
  let O := bondsByParity n 0
  let E := bondsByParity n 1
  let X := word P O
  let D := word P E * X
  have hQP (i) : IsStarProjection (Q i) := ⟨hiQ i, (hQ i).isHermitian.isSelfAdjoint⟩
  have hP (i) : IsStarProjection (P i) := (hQP i).one_sub
  have hPs (i) : SupportedOn (bondSites n i) (P i) := complement_supported Q hs i
  have hO (i) (hi : i ∈ O) (j) (hj : j ∈ O) : Commute (P i) (P j) :=
    native_layer_commutes P O hPs 0 (fun _ => mem_bondsByParity) i hi j hj
  have hE (i) (hi : i ∈ E) (j) (hj : j ∈ E) : Commute (P i) (P j) :=
    native_layer_commutes P E hPs 1 (fun _ => mem_bondsByParity) i hi j hj
  have hXproj : IsStarProjection X := by
    apply isStarProjection_prod
    · intro Y hY
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hY
      exact hP i
    · intro Y hY Z hZ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hY
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hZ
      exact hO i hi j hj
  have hX i (hi : i ∈ O.toFinset) : Q i * X=0 := by
    have hiO : i ∈ O := List.mem_toFinset.mp hi
    have h := absorb_word_of_mem (P i) P O hiO (hP i).isIdempotentElem
      (fun j hj _ => hO i hiO j hj)
    change (1-Q i)*X=X at h
    rw [sub_mul, one_mul] at h
    exact sub_eq_self.mp h
  have hcom i (hi : i ∈ O.toFinset) j (hj : j ∈ E) (hj0 : bondNeighbors i j=false) :
      Commute (Q i) (P j) := by
    have hn : ¬ Close 1 i j := by
      have hi0 := mem_bondsByParity (List.mem_toFinset.mp hi)
      have hj1 := mem_bondsByParity hj
      intro hc
      unfold Close at hc
      have hnear : i+1=j ∨ j+1=i := by omega
      have hb : bondNeighbors i j=true := by simpa only [bondNeighbors, decide_eq_true_eq] using hnear
      simp [hj0] at hb
    have h := native_bond_commutes Q hs i j hn
    change Q i*(1-Q j)=(1-Q j)*Q i
    rw [mul_sub, sub_mul, mul_one, one_mul, h.eq]
  have hf := fine_energy_operator_bound P Q bondNeighbors O.toFinset E X
    (fun j _ => hP j) (fun i _ => hQP i) hcom hE
    (fun i _ => bonds_at_most_two i E (parity_nodup n 1))
    (fun j _ => bonds_column_degree O.toFinset j) hX
  have ha : advance P E X=D := advance_eq_word_mul P E X hE
  have hcomp (i : ℕ) : 1-P i=Q i := by dsimp [P]; abel
  have hgram : gram X=X := by
    rw [gram, hXproj.isSelfAdjoint.star_eq]
    exact hXproj.isIdempotentElem
  dsimp only at hf
  rw [ha, hgram] at hf
  simp only [hcomp, gram] at hf
  exact hf.trans (nsmul_le_nsmul_right (sub_le_sub_right hXproj.le_one _) 4)

end Detectability.Internal.FineChain

namespace Detectability.Internal.Ground

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Classical
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Words Detectability.Internal.WindowKernels Detectability.Internal.Windows
open Detectability.Internal.Layers Detectability.Internal.FineChain

variable {n : ℕ} {d : Fin n → ℕ}

/-- The actual open-chain Hamiltonian, the sum of its n-1 nearest-neighbor terms. -/
noncomputable def fineHamiltonian (Q : ℕ → SpinOp d) : SpinOp d :=
  ∑ i ∈ Finset.range (n-1), Q i

theorem physical_energy_split (Q : ℕ → SpinOp d) :
    (∑ i ∈ (bondsByParity n 0).toFinset, Q i) + ((bondsByParity n 1).map Q).sum =
      fineHamiltonian Q := by
  have hset (r : ℕ) : (bondsByParity n r).toFinset =
      (Finset.range (n-1)).filter (fun i => i%2=r) := by
    ext i
    simp [bondsByParity]
  let E := bondsByParity n 1
  have hsum : (E.map Q).sum = ∑ i ∈ E.toFinset, Q i := by
    rw [Finset.sum_list_map_count]
    exact Finset.sum_congr rfl fun i hi => by
      rw [List.count_eq_one_of_mem (parity_nodup n 1) (List.mem_toFinset.mp hi), one_nsmul]
  rw [hsum, hset, hset]
  have hf : (Finset.range (n-1)).filter (fun i => i%2=1) =
      (Finset.range (n-1)).filter (fun i => ¬ i%2=0) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr,h1⟩
      exact ⟨hr, by simp [h1]⟩
    · rintro ⟨hr,h0⟩
      exact ⟨hr, (Nat.mod_two_eq_zero_or_one i).resolve_left h0⟩
  rw [hf, Finset.sum_filter_add_sum_filter_not]
  rfl

/-- Orthogonal projection onto the actual common fine-term kernel. -/
noncomputable def chainGround (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef)
    (hd : ∀ x, 0 < d x) : SpinOp d :=
  physicalBlockAllowed (Finset.univ : Finset (Fin n)) (fun x => ⟨0, hd x.1⟩)
    (Finset.range (n-1)) Q (fun i _ => hQ i)

theorem chainGround_projection (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef)
    (hd : ∀ x, 0 < d x) :
    IsStarProjection (chainGround Q hQ hd) :=
  ⟨physicalBlockAllowed_idempotent _ _ _ _ _,
    (physicalBlockAllowed_hermitian _ _ _ _ _).isSelfAdjoint⟩

theorem chainGround_fixed_iff (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef)
    (hd : ∀ x, 0 < d x) (hs : ∀ i, SupportedOn (bondSites n i) (Q i))
    (hiQ : ∀ i, Q i*Q i=Q i) (v : SpinWord d → ℂ) :
    chainGround Q hQ hd *ᵥ v = v ↔ ∀ i ∈ Finset.range (n-1), Q i *ᵥ v=0 :=
  physicalBlockFixed_iff _ _ _ Q (fun i _ => (hs i).mono (Finset.subset_univ _))
    (fun i _ => hQ i) (fun i _ => hiQ i) v

theorem chainGround_absorbs (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef)
    (hd : ∀ x, 0 < d x) (hs : ∀ i, SupportedOn (bondSites n i) (Q i))
    (hiQ : ∀ i, Q i*Q i=Q i) {i : ℕ} (hi : i ∈ Finset.range (n-1)) :
    (1-Q i)*chainGround Q hQ hd = chainGround Q hQ hd ∧
      chainGround Q hQ hd*(1-Q i) = chainGround Q hQ hd :=
  physicalBlockAbsorbs _ _ _ Q (fun i _ => (hs i).mono (Finset.subset_univ _))
    (fun i _ => hQ i) (fun i _ => hiQ i) hi

theorem chainGround_fineLayer (r : ℕ) (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef)
    (hd : ∀ x, 0 < d x) (hs : ∀ i, SupportedOn (bondSites n i) (Q i))
    (hiQ : ∀ i, Q i*Q i=Q i) :
    let X := word (fun i => 1-Q i) (bondsByParity n r)
    let G := chainGround Q hQ hd
    X*G=G ∧ G*X=G := by
  dsimp only
  have hmem (i) (hi : i ∈ bondsByParity n r) : i ∈ Finset.range (n-1) := by
    simp [bondsByParity] at hi
    simpa using hi.1
  exact ⟨right_fixed_word _ _ _ (fun i hi => (chainGround_absorbs Q hQ hd hs hiQ (hmem i hi)).1),
    left_fixed_word _ _ _ (fun i hi => (chainGround_absorbs Q hQ hd hs hiQ (hmem i hi)).2)⟩

set_option maxHeartbeats 600000 in
theorem windowProjector_ground (q off b : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i))
    (hiQ : ∀ i, Q i*Q i=Q i) :
    let P := windowProjector q off b Q hQ hd
    let G := chainGround Q hQ hd
    P*G=G ∧ G*P=G := by
  dsimp only
  let G := chainGround Q hQ hd
  let P := windowProjector q off b Q hQ hd
  let s := internalBonds n q off b
  have hf (i : ℕ) (hi : i ∈ s) : SupportedOn (windowSites n q off b) (Q i) :=
    (hs i).mono (Finset.mem_filter.mp hi).2
  obtain ⟨Z, -, hZ⟩ := physicalBlockComplementFactor (windowSites n q off b)
    (fun i => ⟨0, hd i.1⟩) s Q hf (fun i _ => hQ i)
  change Z * (∑ i ∈ s, Q i)=1-P at hZ
  have hzero : (∑ i ∈ s, Q i)*G=0 := by
    rw [Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have h := (chainGround_absorbs Q hQ hd hs hiQ (Finset.mem_filter.mp hi).1).1
    change (1-Q i)*G=G at h
    rw [sub_mul, one_mul] at h
    exact sub_eq_self.mp h
  have hPzero : (1-P)*G=0 := by rw [← hZ, mul_assoc, hzero, mul_zero]
  rw [sub_mul, one_mul, sub_eq_zero] at hPzero
  refine ⟨hPzero.symm, ?_⟩
  have hGstar : star G=G := (chainGround_projection Q hQ hd).isSelfAdjoint.star_eq
  have hPstar : star P=P := (windowProjector_projection q off b Q hQ hd).isSelfAdjoint.star_eq
  have h := congrArg (fun X : SpinOp d => star X) hPzero.symm
  change star (P*G)=star G at h
  rw [star_mul, hGstar, hPstar] at h
  exact h

theorem chainGround_coarseLayer (q off : ℕ) (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef)
    (hd : ∀ x, 0 < d x) (hs : ∀ i, SupportedOn (bondSites n i) (Q i))
    (hiQ : ∀ i, Q i*Q i=Q i) :
    let X := (windowLayer q off Q hQ hd).prod
    let G := chainGround Q hQ hd
    X*G=G ∧ G*X=G := by
  dsimp only
  exact ⟨right_fixed_word _ _ _ (fun i _ => (windowProjector_ground q off i Q hQ hd hs hiQ).1),
    left_fixed_word _ _ _ (fun i _ => (windowProjector_ground q off i Q hQ hd hs hiQ).2)⟩

theorem windowProjector_fixed_iff (q off b : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (v : SpinWord d → ℂ) :
    windowProjector q off b Q hQ hd *ᵥ v=v ↔ ∀ i ∈ internalBonds n q off b, Q i *ᵥ v=0 :=
  physicalBlockFixed_iff _ _ _ Q (fun i hi => (hs i).mono (Finset.mem_filter.mp hi).2)
    (fun i _ => hQ i) (fun i _ => hiQ i) v

/-- The two staggered layers, read as their individual local ground constraints,
have exactly the same ground space as the original fine terms. -/
theorem staggered_ground_exact (q : ℕ) (hq : 0 < q) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (v : SpinWord d → ℂ) :
    chainGround Q hQ hd *ᵥ v=v ↔
      (∀ b ∈ windowIndices n q 0, windowProjector q 0 b Q hQ hd *ᵥ v=v) ∧
      (∀ b ∈ windowIndices n q q, windowProjector q q b Q hQ hd *ᵥ v=v) := by
  rw [chainGround_fixed_iff Q hQ hd hs hiQ]
  constructor
  · intro h
    exact ⟨fun b _ => (windowProjector_fixed_iff q 0 b Q hQ hd hs hiQ v).mpr
        (fun i hi => h i (Finset.mem_filter.mp hi).1),
      fun b _ => (windowProjector_fixed_iff q q b Q hQ hd hs hiQ v).mpr
        (fun i hi => h i (Finset.mem_filter.mp hi).1)⟩
  · rintro ⟨h0,h1⟩ i hi
    have hv : i+1<n := by have := Finset.mem_range.mp hi; omega
    rcases staggered_cover n q i hq hv with ⟨b,hb,hsub⟩ | ⟨b,hb,hsub⟩
    · exact (windowProjector_fixed_iff q 0 b Q hQ hd hs hiQ v).mp (h0 b hb) i
        (Finset.mem_filter.mpr ⟨hi,hsub⟩)
    · exact (windowProjector_fixed_iff q q b Q hQ hd hs hiQ v).mp (h1 b hb) i
        (Finset.mem_filter.mpr ⟨hi,hsub⟩)

end Detectability.Internal.Ground

end TruthMines.Core.OperatorTheory.ManyBody
