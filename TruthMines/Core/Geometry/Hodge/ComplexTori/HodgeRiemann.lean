module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.PrimitivePairCoefficients
public import TruthMines.Core.Geometry.Hodge.ComplexTori.ExteriorShuffle
public import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration

/-!
# Hodge–Riemann pairing for flat compact complex tori

The pairing integrates the actual wedge product of invariant smooth
representatives with the flat Kähler power. The orthogonality clause follows from the
full rotation characters. Primitive positivity is the signed
complementary-coefficient formula for the same geometric integral.
This is Arapura, Theorem 13.1.3, for flat compact complex tori.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TorusLefschetz TorusLefschetzFrame TorusIntegration
open TorusLefschetzCoefficients TorusLefschetzWedge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open Module Set Function TorusPrimitiveCoefficients TorusLefschetzPairs

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

variable [FiniteDimensional ℝ E]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (v : Basis (Fin (n*2)) ℤ L)

/-- The actual invariant top form representing a ∧ b ∧ ω^(n-k). -/
def pairingTopForm (k : ℕ) (hk : k ≤ n) (a b : TorusDeRhamCohomology L k) :
    TorusSmoothForm L (n*2) :=
  let a₀ := (torusDeRhamEquiv L k).symm a
  let b₀ := (torusDeRhamEquiv L k).symm b
  let c := wedgeCovector a₀ (iterCov B k (n-k) b₀)
  TorusSmoothForm.constant L (n*2) (cast (congrArg (fun j => Alt j E)
    (by omega : k+(k+2*(n-k))=n*2)) c)

/-- The signed oriented integral defining the Hodge–Riemann pairing. -/
def torusHodgePairing (k : ℕ) (hk : k ≤ n) (a b : TorusDeRhamCohomology L k) : ℂ :=
  (-1 : ℂ)^(k*(k-1)/2) * topIntegral L B v (pairingTopForm B L k hk a b)

/-- The Weil-corrected square of a pure class of type (p,k-p). -/
def torusHodgeSquare (k : ℕ) (hk : k ≤ n) (p : Fin (k+1))
    (a : TorusDeRhamCohomology L k) : ℂ :=
  Complex.I ^ (2 * (p.val : ℤ) - (k : ℤ)) * torusHodgePairing B L v k hk a (torusConjCohom L a)

/-- Geometric Hodge–Riemann orthogonality and primitive positivity on the smooth torus. -/
def TorusHodgeRiemannStatement : Prop :=
  (∀ (k : ℕ) (hk : k ≤ n) (p r : Fin (k+1)) (a b : TorusDeRhamCohomology L k),
    a ∈ torusPureClasses L p.val → b ∈ torusPureClasses L r.val → p.val+r.val ≠ k →
      torusHodgePairing B L v k hk a b = 0) ∧
  (∀ (k : ℕ) (hk : k ≤ n) (p : Fin (k+1)) (a : TorusDeRhamCohomology L k),
    a ∈ torusPureClasses L p.val → a ∈ torusPrimitiveSubmodule L B k → a ≠ 0 →
      (torusHodgeSquare B L v k hk p a).im = 0 ∧ 0 < (torusHodgeSquare B L v k hk p a).re)

private theorem wedge_rotation {k l : ℕ} (a : Alt k E) (b : Alt l E) (t : ℝ) (A B : ℂ)
    (ha : ∀ w, a (rotateSlots w t)=A*a w) (hb : ∀ w, b (rotateSlots w t)=B*b w)
    (v : Fin (k+l) → E) :
    wedgeCovector a b (rotateSlots v t) = (A*B) * wedgeCovector a b v := by
  classical
  change wedgeAlt a b (rotateSlots v t) = (A*B) * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
    change Equiv.Perm.sign σ •
        (a (rotateSlots (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) t) *
         b (rotateSlots (fun i => v (finSumFinEquiv (σ (Sum.inr i)))) t)) =
       (A*B) * (Equiv.Perm.sign σ •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
         b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    rw [ha, hb]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring

private theorem omega_rotate (t : ℝ) (v : Fin 2 → E) :
    flatOmega B (rotateSlots v t) = flatOmega B v := by
  have h := (hodgeWeight_iff_rotationCharacter (flatOmega B) 1).1 (flatOmega_type11 B) v t
  have hv : weight 2 1 = 0 := by norm_num [weight]
  simpa only [hv, smul_zero, Complex.exp_zero, one_mul] using h

private theorem iterCov_rotation {k : ℕ} (r : ℕ) (a : Alt k E) (t : ℝ) (A : ℂ)
    (ha : ∀ w, a (rotateSlots w t)=A*a w) (v : Fin (k+2*r) → E) :
    iterCov B k r a (rotateSlots v t) = A * iterCov B k r a v := by
  induction r with
  | zero => exact ha v
  | succ r ih =>
    change wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r)
        (iterCov B k r a) (rotateSlots v t) =
      A * wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r)
        (iterCov B k r a) v
    simp only [flatWedgeCovector_shuffle, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hΩ : ![rotateSlots v t i.castSucc, rotateSlots v t j.succ] =
        rotateSlots ![v i.castSucc, v j.succ] t := by
      funext h
      fin_cases h <;> rfl
    have hv :
        j.removeNth (i.castSucc.removeNth (rotateSlots v t)) =
          rotateSlots (j.removeNth (i.castSucc.removeNth v)) t := rfl
    rw [hΩ, omega_rotate, hv, ih]
    simp only [zsmul_eq_mul]
    ring

private theorem topValue_injective :
    Injective (fun a : Alt (n*2) E => a (realFrame B)) := by
  intro a b h
  apply coeffLinear_injective (realFrame B)
  funext s
  have hs : s.val = Finset.univ :=
    Finset.eq_univ_of_card s.val (s.property.trans (Fintype.card_fin _).symm)
  have he : (s.val.orderEmbOfFin s.property : Fin (n*2) → Fin (n*2)) = id :=
    (Finset.orderEmbOfFin_unique _ (fun i => hs ▸ Finset.mem_univ i) strictMono_id).symm
  simpa only [coeffLinear_apply,tuple,he,Function.comp_id] using h

include B in
private theorem topWeight_zero (a : Alt (n*2) E) : K a = 0 := by
  classical
  apply topValue_injective B
  change (K a) (realFrame B) = 0
  rw [K_apply]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨⟨i,b⟩,rfl⟩ := (pairIndex n).surjective j
  cases b
  · have hn := (pair_lt i).ne
    rw [J_frame_left]
    apply a.map_eq_zero_of_eq _ _ hn
    rw [Function.update_self, Function.update_of_ne hn.symm]
  · have hn := (pair_lt i).ne.symm
    rw [J_frame_right, a.map_update_smul]
    suffices h : a (Function.update (realFrame B) (pairIndex n (i,true))
        (realFrame B (pairIndex n (i,false)))) = 0 by rw [h, smul_zero]
    apply a.map_eq_zero_of_eq _ _ hn
    rw [Function.update_self, Function.update_of_ne hn.symm]

private theorem cast_rotate {d e : ℕ} (h : d=e) (a : Alt d E)
    (C : ℝ → ℂ) (ha : ∀ u t, a (rotateSlots u t) = C t * a u) :
    ∀ v t, (cast (congrArg (fun j => Alt j E) h) a) (rotateSlots v t) =
      C t * (cast (congrArg (fun j => Alt j E) h) a) v := by
  subst e
  exact ha

/-- The signed geometric bilinear pairing vanishes on noncomplementary Hodge types. -/
theorem torusHodgePairing_orthogonal (k : ℕ) (hk : k ≤ n) (p r : Fin (k+1))
    (a b : TorusDeRhamCohomology L k) (ha : a ∈ torusPureClasses L p.val)
    (hb : b ∈ torusPureClasses L r.val) (hpr : p.val+r.val ≠ k) :
    torusHodgePairing B L v k hk a b = 0 := by
  let a₀ := (torusDeRhamEquiv L k).symm a
  let b₀ := (torusDeRhamEquiv L k).symm b
  let m := p.val+r.val+(n-k)
  let d := wedgeCovector a₀ (iterCov B k (n-k) b₀)
  have ht : k+(k+2*(n-k))=n*2 := by omega
  let dt := cast (congrArg (fun j => Alt j E) ht) d
  have hA := (hodgeWeight_iff_rotationCharacter a₀ p.val).1 ((torusDeRham_type_iff_constant L p a).1 ha)
  have hB := (hodgeWeight_iff_rotationCharacter b₀ r.val).1 ((torusDeRham_type_iff_constant L r b).1 hb)
  have hw : weight (n*2) m = weight k p.val + weight k r.val := by
    simp only [m, weight, Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hdt := cast_rotate ht d (fun t => Complex.exp (t • weight (n*2) m)) (by
    intro x t
    rw [hw, smul_add, Complex.exp_add]
    exact wedge_rotation a₀ _ t _ _ (fun u => hA u t)
      (fun u => iterCov_rotation B (n-k) b₀ t _ (fun w => hB w t) u) x)
  have hK := (hodgeWeight_iff_rotationCharacter dt m).2 hdt
  rw [topWeight_zero B] at hK
  have hwne : weight (n*2) m ≠ 0 := by
    intro hh
    have hzero := (mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero
    have hcast : ((n*2 : ℕ) : ℂ) = 2*(n : ℂ) := by push_cast; ring
    rw [hcast] at hzero
    have hm : m = n := Nat.cast_injective
      (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (sub_eq_zero.mp hzero))
    dsimp [m] at hm
    omega
  have hz : dt = 0 := (smul_eq_zero.mp hK.symm).resolve_left hwne
  have he : pairingTopForm B L k hk a b = TorusSmoothForm.constant L _ dt := rfl
  rw [torusHodgePairing, he, hz, map_zero, topIntegral,
    TorusDolbeaultFourier.formCoeff_zero]
  simp

private theorem weilPhase (k p : ℕ) :
    Complex.exp ((Real.pi/2 : ℝ) • weight k p) = Complex.I ^ (2*(p:ℤ)-(k:ℤ)) := by
  have he : (Real.pi/2 : ℝ) • weight k p =
      (((2*(p:ℤ)-(k:ℤ)) : ℤ) : ℂ) * ((Real.pi : ℂ)/2 * Complex.I) := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, weight]
    ring
  rw [he, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

variable {k : ℕ}

private def pairedIndices (s : powersetCard (Fin (n*2)) k) : Finset (Index (Fin n)) :=
  s.val.map (pairIndex n).symm.toEmbedding

private theorem pairedIndices_card (s : powersetCard (Fin (n*2)) k) :
    (pairedIndices s).card=k := by rw [pairedIndices, Finset.card_map, s.property]

private theorem pairedIndices_back (s : powersetCard (Fin (n*2)) k) :
    (pairedIndices s).map (pairIndex n).toEmbedding = s.val := by
  ext y
  simp [pairedIndices]

private theorem pairedIndices_compl_back (s : powersetCard (Fin (n*2)) k) :
    (pairedIndices s)ᶜ.map (pairIndex n).toEmbedding = s.valᶜ := by
  ext y
  simp [pairedIndices]

private theorem pairedIndices_flip (s : powersetCard (Fin (n*2)) k) :
    (pairedIndices (swapped s)).map flipLabel.toEmbedding = pairedIndices s := by
  ext ⟨i,j⟩
  simp [pairedIndices, swapped, flipLabel, swapSlots_symm_pair]

private theorem pairedBlocks_card (s : powersetCard (Fin (n*2)) k) :
    fullPairCount (pairedIndices (swapped s)) = (completePairs s).card := by
  unfold fullPairCount
  congr 1
  ext i
  simp [completePairs, full, pairedIndices, swapped, swapSlots_symm_pair, and_comm]

private theorem actual_complementary_coeff (a : Alt k E) (hk : k ≤ n)
    (ha : down (encoded B k a) = 0) (s : powersetCard (Fin (n*2)) k) :
    iterCov B k (n-k) a
        (realFrame B ∘ takeComplement (by omega : k+(k+2*(n-k))=n*2) s) =
      ((n-k).factorial : ℂ) * ((-1 : ℂ)^(completePairs s).card *
        a (selectedCovTuple B (swapped s))) := by
  have hc : (pairedIndices s)ᶜ.card = k+2*(n-k) := by
    rw [Finset.card_compl,full_rank_count, Fintype.card_fin, pairedIndices_card]
    omega
  have h := paired_primitive_complement (encoded B k a) k (encode B k a).property
    (by simpa only [Fintype.card_fin] using hk) ha _ (pairedIndices_card (swapped s))
  rw [Fintype.card_fin, pairedIndices_flip, pairedBlocks_card, ← encoded_iterCov] at h
  have e₁ : ((pairedIndices s)ᶜ.map (pairIndex n).toEmbedding).orderEmbOfFin
      (by rw [Finset.card_map,hc]) = s.valᶜ.orderEmbOfFin (by
        rw [Finset.card_compl,Fintype.card_fin,s.property]; omega) := by
    congr 1
    exact pairedIndices_compl_back s
  have e₂ : ((pairedIndices (swapped s)).map (pairIndex n).toEmbedding).orderEmbOfFin
      (by rw [Finset.card_map,pairedIndices_card]) =
        (swapped s).val.orderEmbOfFin (swapped s).property := by
    congr 1
    exact pairedIndices_back (swapped s)
  simpa only [encoded_apply, encode_apply, dif_pos hc, dif_pos (pairedIndices_card (swapped s)),
    e₁,e₂, selectedCovTuple,takeSorted,takeComplement] using h



private theorem encoded_conj (q : TorusDeRhamCohomology L k) (T : Finset (Index (Fin n))) :
    encoded B k ((torusDeRhamEquiv L k).symm (torusConjCohom L q)) T =
      (starRingEnd ℂ) (encoded B k ((torusDeRhamEquiv L k).symm q) T) := by
  by_cases h : T.card=k
  · simp only [encoded_apply, encode_apply, dif_pos h, torusDeRhamEquiv_symm_conj_apply]
  · simp [encoded_apply, encode_apply, h]

private theorem primitive_conjugate_down (q : TorusDeRhamCohomology L k) (hk : k ≤ n)
    (hp : q ∈ torusPrimitiveSubmodule L B k) :
    down (encoded B k ((torusDeRhamEquiv L k).symm (torusConjCohom L q))) = 0 := by
  let a := (torusDeRhamEquiv L k).symm q
  let b := (torusDeRhamEquiv L k).symm (torusConjCohom L q)
  have h0 : down (encoded B k a) = 0 := actual_primitive_down L B k hk ⟨q,hp⟩
  suffices h : ∀ S, down (encoded B k b) S = (starRingEnd ℂ) (down (encoded B k a) S) by
    funext S
    rw [h,h0]
    simp
  intro S
  simp only [down, LinearMap.sum_apply, coeff_sum_apply, downOne_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : empty i S
  · simp only [hi, if_true, a,b,encoded_conj]
  · simp [hi]

private theorem phase_cancel (p : Fin (k+1)) :
    Complex.I ^ (2*(p.val:ℤ)-(k:ℤ)) *
      Complex.exp ((Real.pi/2 : ℝ) • weight k (k-p.val)) = 1 := by
  have hp : p.val ≤ k := by omega
  rw [← weilPhase, ← Complex.exp_add, ← smul_add]
  have hw : weight k p.val + weight k (k-p.val) = 0 := by
    simp only [weight, Nat.cast_sub hp]
    ring
  rw [hw, smul_zero, Complex.exp_zero]

private theorem phase_conjugate_coeff (q : TorusDeRhamCohomology L k) (p : Fin (k+1))
    (hq : q ∈ torusPureClasses L p.val) (s : powersetCard (Fin (n*2)) k) :
    let b := (torusDeRhamEquiv L k).symm (torusConjCohom L q)
    Complex.I ^ (2*(p.val:ℤ)-(k:ℤ)) *
      ((-1 : ℂ)^(∑ j : Fin k, (takeSorted s j).val) *
        ((-1 : ℂ)^(completePairs s).card * b (selectedCovTuple B (swapped s)))) =
      (starRingEnd ℂ) (((torusDeRhamEquiv L k).symm q) (selectedCovTuple B s)) := by
  intro b
  have hp : p.val ≤ k := by omega
  let p' : Fin (k+1) := ⟨k-p.val, by omega⟩
  have htype : torusConjCohom L q ∈ torusPureClasses L p'.val :=
    (torusConjCohom_pure_iff L hp q).2 hq
  have hb : K b = weight k p'.val • b :=
    (torusDeRham_type_iff_constant L p' (torusConjCohom L q)).1 htype
  have hc := (hodgeWeight_iff_rotationCharacter b p'.val).1 hb (selectedCovTuple B s) (Real.pi/2)
  rw [← rotated_selected_coeff, hc, ← mul_assoc]
  change Complex.I ^ (2*(p.val:ℤ)-(k:ℤ)) *
      Complex.exp ((Real.pi/2 : ℝ) • weight k (k-p.val)) * b (selectedCovTuple B s) = _
  rw [phase_cancel p,one_mul]
  exact torusDeRhamEquiv_symm_conj_apply L q _

/-- The Weil-corrected geometric square is the factorial times the cell volume times the sum
of squared absolute values of the invariant coefficients. -/
theorem primitive_pairing_formula (q : TorusDeRhamCohomology L k) (hk : k ≤ n)
    (p : Fin (k+1)) (hType : q ∈ torusPureClasses L p.val) (hP : q ∈ torusPrimitiveSubmodule L B k) :
    torusHodgeSquare B L v k hk p q =
      ((cellVolume L B v * ((n-k).factorial : ℝ) *
        ∑ s : powersetCard (Fin (n*2)) k, Complex.normSq
          (((torusDeRhamEquiv L k).symm q) (selectedCovTuple B s)) : ℝ) : ℂ) := by
  let A := (torusDeRhamEquiv L k).symm q
  let b := (torusDeRhamEquiv L k).symm (torusConjCohom L q)
  let D := iterCov B k (n-k) b
  let phase : ℂ := Complex.I ^ (2*(p.val:ℤ)-(k:ℤ))
  let vol : ℂ := (cellVolume L B v : ℂ)
  have h := signed_wedge_formula (by omega : k+(k+2*(n-k))=n*2) A D (realFrame B)
  have hsum : phase *
      (∑ s : powersetCard (Fin (n*2)) k, (-1 : ℂ)^(∑ j : Fin k, (takeSorted s j).val) *
        (A (selectedCovTuple B s) *
          D (realFrame B ∘ takeComplement (by omega : k+(k+2*(n-k))=n*2) s))) =
      ((n-k).factorial : ℂ) * (∑ s : powersetCard (Fin (n*2)) k,
        (Complex.normSq (A (selectedCovTuple B s)) : ℂ)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change phase * (_ * (A (selectedCovTuple B s) * iterCov B k (n-k) b _)) = _
    rw [actual_complementary_coeff B b hk (primitive_conjugate_down B L q hk hP) s]
    let Sg : ℂ := (-1 : ℂ)^(∑ j : Fin k, (takeSorted s j).val)
    let Pg : ℂ := (-1 : ℂ)^(completePairs s).card
    have he : phase * (Sg * (Pg * b (selectedCovTuple B (swapped s)))) =
        (starRingEnd ℂ) (A (selectedCovTuple B s)) :=
      phase_conjugate_coeff B L q p hType s
    change phase * (Sg * (A (selectedCovTuple B s) *
      (((n-k).factorial : ℂ) * (Pg * b (selectedCovTuple B (swapped s)))))) = _
    calc
      _ = ((n-k).factorial : ℂ) * (A (selectedCovTuple B s) *
        (phase * (Sg * (Pg * b (selectedCovTuple B (swapped s)))))) := by ring
      _ = _ := by rw [he, Complex.mul_conj]
  unfold torusHodgeSquare torusHodgePairing pairingTopForm
  rw [topIntegral_constant]
  change phase * ((-1 : ℂ)^(k*(k-1)/2) * (vol *
    (cast (congrArg (fun j => Alt j E) (by omega : k+(k+2*(n-k))=n*2)) (wedgeCovector A D))
      (realFrame B))) = _
  simp only [selectedCovTuple] at hsum
  rw [mul_left_comm ((-1 : ℂ)^(k*(k-1)/2)) vol, mul_left_comm phase vol, h, hsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, A, vol, selectedCovTuple]
  ring

/-- Primitive pure nonzero classes have real, strictly positive corrected square. -/
theorem primitive_pairing_positive (q : TorusDeRhamCohomology L k) (hk : k ≤ n)
    (p : Fin (k+1)) (hType : q ∈ torusPureClasses L p.val) (hP : q ∈ torusPrimitiveSubmodule L B k)
    (hqn : q ≠ 0) :
    (torusHodgeSquare B L v k hk p q).im=0 ∧ 0 < (torusHodgeSquare B L v k hk p q).re := by
  rw [primitive_pairing_formula B L v q hk p hType hP]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  let A := (torusDeRhamEquiv L k).symm q
  have hn : A ≠ 0 := fun h => hqn ((torusDeRhamEquiv L k).symm.injective (h.trans
    ((torusDeRhamEquiv L k).symm.map_zero).symm))
  have hS : ∃ s, A (selectedCovTuple B s) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hn
    apply TorusLefschetzCoefficients.coeffLinear_injective (realFrame B)
    funext s
    exact h s
  refine mul_pos (mul_pos (cellVolume_pos L B v) (by exact_mod_cast Nat.factorial_pos (n-k))) ?_
  obtain ⟨s,hs⟩ := hS
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨s,Finset.mem_univ _,
    Complex.normSq_pos.mpr hs⟩

/-- The Hodge–Riemann bilinear relations for every flat Hermitian metric on a compact complex torus. -/
theorem torusHodgeRiemann : TorusHodgeRiemannStatement B L v :=
  ⟨fun k hk p r a b ha hb h => torusHodgePairing_orthogonal B L v k hk p r a b ha hb h,
    fun k hk p a ht hp hn => primitive_pairing_positive B L v a hk p ht hp hn⟩

end

end TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

end
