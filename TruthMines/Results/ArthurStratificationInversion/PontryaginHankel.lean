-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.Statement
public import TruthMines.Results.HigherRankBeyondEndoscopy.NakayamaPeriodicity
public import TruthMines.Results.HigherRankBeyondEndoscopy.MonicShiftReduction
import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Tactic

/-!
# The monogenic coefficient and its finite Fourier transform

The arithmetic argument uses polynomial-ideal preimages and additive fibers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial ArithmeticFunction.Moebius

/-- Polynomial-ideal preimages of ideals counted in the original monogenic order. -/
def intIdealPreimageEquiv (N : ℕ) (b : Fin (N - 1) → ℤ) (c : ℤ) (d : ℕ) :
    {I : Ideal (MonogenicOrder ℤ N b c) //
      Nat.card (MonogenicOrder ℤ N b c ⧸ I) = d} ≃
      {J : Ideal ℤ[X] // steinbergCharPoly N b c ∈ J ∧ Nat.card (ℤ[X] ⧸ J) = d} := by
  let P := steinbergCharPoly N b c
  refine (HigherRankBeyondEndoscopy.idealCardSubtypeEquivOfRingEquiv
    (HigherRankBeyondEndoscopy.adjoinRootEquivPolyQuot P) d).trans ?_
  refine (HigherRankBeyondEndoscopy.idealAboveCardEquivQuotIdeal (Ideal.span {P}) d).symm.trans ?_
  exact
    { toFun := fun J => ⟨J.1, J.2.1 (Ideal.subset_span rfl), J.2.2⟩
      invFun := fun J => ⟨J.1, (Ideal.span_singleton_le_iff_mem J.1).2 J.2.1, J.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The same finite-cardinality count expressed by ideals of the polynomial ring. -/
theorem intIdealCount_eq_preimage_card (N : ℕ) (b : Fin (N - 1) → ℤ) (c : ℤ) (d : ℕ) :
    intIdealCount N b c d =
      Nat.card {J : Ideal ℤ[X] // steinbergCharPoly N b c ∈ J ∧ Nat.card (ℤ[X] ⧸ J) = d} :=
  Nat.card_congr (intIdealPreimageEquiv N b c d)

private theorem quotient_natCast_eq_zero (J : Ideal ℤ[X]) {d M : ℕ}
    (hJ : Nat.card (ℤ[X] ⧸ J) = d) (hd : d ∣ M) :
    (M : ℤ[X] ⧸ J) = 0 := by
  obtain ⟨k, rfl⟩ := hd
  have hz : d • (1 : ℤ[X] ⧸ J) = 0 := by
    rw [← hJ]
    exact card_nsmul_eq_zero'
  rw [Nat.cast_mul, ← nsmul_one, hz, zero_mul]

private theorem quotient_C_eq_of_congr (J : Ideal ℤ[X]) {d M : ℕ}
    (hJ : Nat.card (ℤ[X] ⧸ J) = d) (hd : d ∣ M) {u v : ℤ}
    (h : (M : ℤ) ∣ u - v) :
    Ideal.Quotient.mk J (C u) = Ideal.Quotient.mk J (C v) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  obtain ⟨k, hk⟩ := h
  rw [hk, map_mul, map_mul]
  have hz : Ideal.Quotient.mk J (C (M : ℤ)) = 0 := by
    rw [map_natCast, map_natCast]
    exact quotient_natCast_eq_zero J hJ hd
  rw [hz, zero_mul]

private theorem steinberg_mem_iff_of_congr (J : Ideal ℤ[X]) {N d M : ℕ}
    (hJ : Nat.card (ℤ[X] ⧸ J) = d) (hd : d ∣ M)
    {b₁ b₂ : Fin (N - 1) → ℤ} (c : ℤ)
    (hb : ∀ i, (M : ℤ) ∣ b₁ i - b₂ i) :
    steinbergCharPoly N b₁ c ∈ J ↔ steinbergCharPoly N b₂ c ∈ J := by
  have hb' := fun i => quotient_C_eq_of_congr J hJ hd (hb i)
  simp only [← Ideal.Quotient.eq_zero_iff_mem, steinbergCharPoly, map_add, map_pow,
    map_sum, map_mul]
  have hsum :
      (∑ i : Fin (N - 1),
        Ideal.Quotient.mk J (C (-1 : ℤ)) ^ ((i : ℕ) + 1) *
          Ideal.Quotient.mk J (C (b₁ i)) *
          Ideal.Quotient.mk J X ^ (N - 1 - (i : ℕ))) =
      ∑ i : Fin (N - 1),
        Ideal.Quotient.mk J (C (-1 : ℤ)) ^ ((i : ℕ) + 1) *
          Ideal.Quotient.mk J (C (b₂ i)) *
          Ideal.Quotient.mk J X ^ (N - 1 - (i : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hb' i]
  rw [hsum]

/-- Congruence modulo any multiple of the ideal index preserves the ideal count. -/
theorem intIdealCount_congr {N d M : ℕ} (hd : d ∣ M)
    {b₁ b₂ : Fin (N - 1) → ℤ} (c : ℤ)
    (hb : ∀ i, (M : ℤ) ∣ b₁ i - b₂ i) :
    intIdealCount N b₁ c d = intIdealCount N b₂ c d := by
  rw [intIdealCount_eq_preimage_card, intIdealCount_eq_preimage_card]
  exact Nat.card_congr
    { toFun := fun J =>
        ⟨J.1, (steinberg_mem_iff_of_congr J.1 J.2.2 hd c hb).1 J.2.1, J.2.2⟩
      invFun := fun J =>
        ⟨J.1, (steinberg_mem_iff_of_congr J.1 J.2.2 hd c hb).2 J.2.1, J.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The periodicity clause of the original first claim. -/
theorem intReducedIdealCoeff_congr {N M : ℕ}
    {b₁ b₂ : Fin (N - 1) → ℤ} (c : ℤ)
    (hb : ∀ i, (M : ℤ) ∣ b₁ i - b₂ i) :
    intReducedIdealCoeff N b₁ c M = intReducedIdealCoeff N b₂ c M := by
  unfold intReducedIdealCoeff
  apply Finset.sum_congr rfl
  intro d hd
  rw [intIdealCount_congr (Nat.dvd_of_mem_divisors hd) c hb]

/-- Only finitely many ideals in a monogenic order have a fixed positive finite index. -/
theorem finite_int_ideal_count (N : ℕ) (hN : 1 ≤ N) (b : Fin (N - 1) → ℤ) (c : ℤ)
    (d : ℕ) (hd : d ≠ 0) :
    Finite {I : Ideal (MonogenicOrder ℤ N b c) //
      Nat.card (MonogenicOrder ℤ N b c ⧸ I) = d} := by
  let R := MonogenicOrder ℤ N b c
  let J : Ideal ℤ := Ideal.span {(d : ℤ)}
  let J₀ : Ideal R := Ideal.map (algebraMap ℤ R) J
  let S := HigherRankBeyondEndoscopy.MonogenicOrder (ℤ ⧸ J) N
    (fun i => Ideal.Quotient.mk J (b i)) (Ideal.Quotient.mk J c)
  have hJ : J ≠ ⊥ := by
    simp [J, hd]
  have : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  have : Module.Finite (ℤ ⧸ J) S :=
    (HigherRankBeyondEndoscopy.steinbergCharPoly_monic hN
      (fun i => Ideal.Quotient.mk J (b i)) (Ideal.Quotient.mk J c)).finite_adjoinRoot
  have : Finite S := Module.finite_of_finite (ℤ ⧸ J)
  have : Finite (Ideal S) := Finite.of_injective (fun I : Ideal S => (I : Set S))
    SetLike.coe_injective
  have : Finite {I : Ideal S // Nat.card (S ⧸ I) = d} := inferInstance
  have hJ₀ (I : Ideal R) (hI : Nat.card (R ⧸ I) = d) : J₀ ≤ I := by
    dsimp [J₀, J]
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one, ← hI]
    exact card_nsmul_eq_zero'
  let e₁ : {I : Ideal R // Nat.card (R ⧸ I) = d} ≃
      {I : Ideal R // J₀ ≤ I ∧ Nat.card (R ⧸ I) = d} :=
    { toFun := fun I => ⟨I.1, hJ₀ I.1 I.2, I.2⟩
      invFun := fun I => ⟨I.1, I.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ := HigherRankBeyondEndoscopy.idealAboveCardEquivQuotIdeal J₀ d
  let e₃ := HigherRankBeyondEndoscopy.idealCardSubtypeEquivOfRingEquiv
    (HigherRankBeyondEndoscopy.monogenicQuotBaseChangeEquiv J N b c) d
  exact Finite.of_injective (e₁.trans (e₂.trans e₃)) (e₁.trans (e₂.trans e₃)).injective

/-- The union of the polynomial-ideal preimages in a fixed finite residue grid. -/
def FourierIdealSupport (N M : ℕ) (c : ℤ) (d : ℕ) :=
  {J : Ideal ℤ[X] // Nat.card (ℤ[X] ⧸ J) = d ∧
    ∃ β : Fin (N - 1) → ZMod M, steinbergCharPoly N (zmodLiftVec N M β) c ∈ J}

/-- Finite support of the ideal expansion, without needing an all-polynomial Hilbert scheme count. -/
theorem finite_fourierIdealSupport (N M : ℕ) [NeZero M] (hN : 1 ≤ N) (c : ℤ)
    (d : ℕ) (hd : d ≠ 0) : Finite (FourierIdealSupport N M c d) := by
  have (β : Fin (N - 1) → ZMod M) :
      Finite {J : Ideal ℤ[X] //
        steinbergCharPoly N (zmodLiftVec N M β) c ∈ J ∧ Nat.card (ℤ[X] ⧸ J) = d} := by
    let _ := finite_int_ideal_count N hN (zmodLiftVec N M β) c d hd
    exact Finite.of_injective (intIdealPreimageEquiv N (zmodLiftVec N M β) c d).symm
      (intIdealPreimageEquiv N (zmodLiftVec N M β) c d).symm.injective
  let f : FourierIdealSupport N M c d →
      Σ β : Fin (N - 1) → ZMod M, {J : Ideal ℤ[X] //
        steinbergCharPoly N (zmodLiftVec N M β) c ∈ J ∧ Nat.card (ℤ[X] ⧸ J) = d} :=
    fun J => ⟨J.2.2.choose, ⟨J.1, J.2.2.choose_spec, J.2.1⟩⟩
  refine Finite.of_injective f ?_
  intro I J h
  apply Subtype.ext
  simpa [f] using congrArg (fun s : Σ β : Fin (N - 1) → ZMod M,
      {J : Ideal ℤ[X] //
        steinbergCharPoly N (zmodLiftVec N M β) c ∈ J ∧ Nat.card (ℤ[X] ⧸ J) = d} =>
          s.2.1) h

/-- The Fourier transform of the unreduced coefficient at index d, on the residue grid M. -/
def rawIdealFourierCoeff (N M d : ℕ) [NeZero M] (c : ℤ) (ξ : Fin (N - 1) → ℤ) : ℂ :=
  ∑ β : Fin (N - 1) → ZMod M,
    (intIdealCount N (zmodLiftVec N M β) c d : ℂ) *
      addCharMod M (-(∑ i, ((β i).val : ℤ) * ξ i))

/-- The original exponential is the native primitive additive character. -/
theorem addCharMod_eq_std (M : ℕ) [NeZero M] (z : ℤ) :
    addCharMod M z = ZMod.stdAddChar (z : ZMod M) := by
  rw [ZMod.stdAddChar_coe]
  rfl

/-- The frequency pairing of the finite Fourier transform. -/
def frequencyPairing {N M : ℕ} (ξ : Fin (N - 1) → ℤ) :
    (Fin (N - 1) → ZMod M) →+ ZMod M where
  toFun β := ∑ i, β i * (ξ i : ZMod M)
  map_zero' := by simp
  map_add' β γ := by simp [add_mul, Finset.sum_add_distrib]

theorem char_liftVec_eq_pairing {N M : ℕ} [NeZero M] (ξ : Fin (N - 1) → ℤ)
    (β : Fin (N - 1) → ZMod M) :
    addCharMod M (-(∑ i, ((β i).val : ℤ) * ξ i)) =
      ZMod.stdAddChar (-frequencyPairing ξ β) := by
  rw [addCharMod_eq_std]
  congr 1
  simp [frequencyPairing]

/-- Decompose the raw transform into the actual ideal preimage fibers. -/
theorem rawIdealFourierCoeff_eq_sum_ideals (N M d : ℕ) [NeZero M] (c : ℤ) (ξ : Fin (N - 1) → ℤ)
    [Fintype (FourierIdealSupport N M c d)] :
    rawIdealFourierCoeff N M d c ξ =
      ∑ J : FourierIdealSupport N M c d, ∑ β : Fin (N - 1) → ZMod M,
        if steinbergCharPoly N (zmodLiftVec N M β) c ∈ J.1
        then ZMod.stdAddChar (-frequencyPairing ξ β) else 0 := by
  classical
  have hcard (β : Fin (N - 1) → ZMod M) :
      (intIdealCount N (zmodLiftVec N M β) c d : ℂ) =
        ∑ J : FourierIdealSupport N M c d,
          if steinbergCharPoly N (zmodLiftVec N M β) c ∈ J.1 then 1 else 0 := by
    let e : {J : Ideal ℤ[X] //
        steinbergCharPoly N (zmodLiftVec N M β) c ∈ J ∧ Nat.card (ℤ[X] ⧸ J) = d} ≃
        {J : FourierIdealSupport N M c d //
          steinbergCharPoly N (zmodLiftVec N M β) c ∈ J.1} :=
      { toFun := fun J => ⟨⟨J.1, J.2.2, ⟨β, J.2.1⟩⟩, J.2.1⟩
        invFun := fun J => ⟨J.1.1, J.2, J.1.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [intIdealCount_eq_preimage_card, Nat.card_congr e, Nat.card_eq_fintype_card]
    simp [Fintype.card_subtype]
  unfold rawIdealFourierCoeff
  simp_rw [hcard, char_liftVec_eq_pairing, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro β _
  split <;> simp

/-- A finite character sum on any fiber vanishes unless the character is trivial on the kernel. -/
theorem ker_le_of_nonzero_fiberSum {G A : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup A] {M : ℕ} [NeZero M] (f : G →+ A) (g : G →+ ZMod M) (y : A)
    (h : (∑ x : G, if f x = y then ZMod.stdAddChar (g x) else 0) ≠ 0) :
    f.ker ≤ g.ker := by
  classical
  intro t ht
  have ht' : f t = 0 := AddMonoidHom.mem_ker.mp ht
  let H : G → ℂ := fun x => if f x = y then ZMod.stdAddChar (g x) else 0
  have hshift (x : G) : H (x + t) = H x * ZMod.stdAddChar (g t) := by
    simp only [H, map_add, ht', add_zero, AddChar.map_add_eq_mul]
    split <;> simp
  have hs : (∑ x : G, H x) = (∑ x : G, H x) * ZMod.stdAddChar (g t) := by
    calc
      (∑ x : G, H x) = ∑ x : G, H (x + t) :=
        (Equiv.sum_comp (Equiv.addRight t) H).symm
      _ = _ := by simp_rw [hshift, ← Finset.sum_mul]
  have hh : (∑ x : G, H x) ≠ 0 := h
  have ht1 : ZMod.stdAddChar (g t) = 1 := by
    apply (mul_left_cancel₀ hh)
    rw [← hs, mul_one]
  apply AddMonoidHom.mem_ker.mpr
  apply ZMod.injective_stdAddChar
  rw [ht1, AddChar.map_zero_eq_one]

/-- A homomorphism annihilating a kernel descends to the actual image. -/
def fiberFunctional {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (f : G →+ A) (g : G →+ B) (h : f.ker ≤ g.ker) : f.range →+ B :=
  (QuotientAddGroup.lift f.ker g h).comp
    (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom

theorem fiberFunctional_apply {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (f : G →+ A) (g : G →+ B) (h : f.ker ≤ g.ker) (x : G) :
    fiberFunctional f g h (f.rangeRestrict x) = g x := by
  change QuotientAddGroup.lift f.ker g h
    ((QuotientAddGroup.quotientKerEquivRange f).symm (f.rangeRestrict x)) = g x
  rw [show (QuotientAddGroup.quotientKerEquivRange f).symm (f.rangeRestrict x) =
    QuotientAddGroup.mk x by
      apply (QuotientAddGroup.quotientKerEquivRange f).injective
      rw [AddEquiv.apply_symm_apply]
      rfl]
  rfl

/-- Two independent cyclic moments force a square divisibility in the image group. -/
theorem order_square_dvd_of_kernels {G A B : Type*}
    [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (f : G →+ A) (g h : G →+ B) (hg : f.ker ≤ g.ker) (hh : f.ker ≤ h.ker)
    (u v : G) (hv : g v = 0) (he : addOrderOf (h v) = addOrderOf (g u)) :
    addOrderOf (g u) ^ 2 ∣ Nat.card A := by
  let g' := fiberFunctional f g hg
  let h' := fiberFunctional f h hh
  let u' := f.rangeRestrict u
  let v' := f.rangeRestrict v
  have hu' : g' u' = g u := fiberFunctional_apply f g hg u
  have hv' : g' v' = 0 := (fiberFunctional_apply f g hg v).trans hv
  have hv'' : h' v' = h v := fiberFunctional_apply f h hh v
  have hr : addOrderOf (g u) ∣ Nat.card g'.range := by
    rw [← hu']
    exact AddSubgroup.addOrderOf_dvd_natCard g'.range ⟨u', rfl⟩
  have hk : addOrderOf (g u) ∣ Nat.card g'.ker := by
    have hmap := addOrderOf_map_dvd (h'.comp g'.ker.subtype)
      (⟨v', AddMonoidHom.mem_ker.mpr hv'⟩ : g'.ker)
    have h0 := hmap.trans (addOrderOf_dvd_natCard
      (⟨v', AddMonoidHom.mem_ker.mpr hv'⟩ : g'.ker))
    change addOrderOf (h' v') ∣ Nat.card g'.ker at h0
    rwa [hv'', he] at h0
  have hf : Nat.card f.range ∣ Nat.card A :=
    ⟨f.range.index, (AddSubgroup.card_mul_index f.range).symm⟩
  exact (by
    rw [pow_two, ← AddSubgroup.card_ker_mul_card_range g']
    exact Nat.mul_dvd_mul hk hr : addOrderOf (g u) ^ 2 ∣ Nat.card f.range).trans hf

/-- A square of the additive order dividing M forces the integer's square to be divisible by M. -/
theorem modulus_dvd_natAbs_sq_of_order_sq_dvd {M : ℕ} [NeZero M] (m : ℤ)
    (h : addOrderOf (m : ZMod M) ^ 2 ∣ M) : M ∣ m.natAbs ^ 2 := by
  let o := addOrderOf (m : ZMod M)
  have hz : (o : ZMod M) * (m : ZMod M) = 0 := by
    rw [← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero _
  have hM : (M : ℤ) ∣ (o : ℤ) * m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast]
    exact hz
  have hM' : M ∣ o * m.natAbs := by
    simpa [Int.natAbs_mul] using (Int.natCast_dvd.mp hM)
  obtain ⟨k, hk⟩ : o ^ 2 ∣ M := h
  have ho : 0 < o := by
    by_contra! hn
    have ho0 : o = 0 := Nat.eq_zero_of_le_zero hn
    simp [ho0, NeZero.ne M] at hk
  have hsmall : o * k ∣ m.natAbs := by
    apply Nat.dvd_of_mul_dvd_mul_left ho
    simpa [hk, pow_two, Nat.mul_assoc] using hM'
  obtain ⟨l, hl⟩ := hsmall
  refine ⟨k * l ^ 2, ?_⟩
  rw [hl, hk]
  ring

/-- Prime-power consequence of a square-divisibility. -/
theorem primePow_half_dvd_of_dvd_sq {q r M : ℕ} (hq : q.Prime) (hm : q ^ r ∣ M) (m : ℤ)
    (h : M ∣ m.natAbs ^ 2) : (q : ℤ) ^ ((r + 1) / 2) ∣ m := by
  rw [← Int.natCast_pow, Int.natCast_dvd]
  by_cases hm0 : m.natAbs = 0
  · simp [hm0]
  · have h1 := (hq.pow_dvd_iff_le_factorization (pow_ne_zero _ hm0)).mp (hm.trans h)
    rw [Nat.factorization_pow] at h1
    apply (hq.pow_dvd_iff_le_factorization hm0).mpr
    simpa using (show (r + 1) / 2 ≤ m.natAbs.factorization q by
      change r ≤ 2 * m.natAbs.factorization q at h1
      omega)

/-- The canonical residue-scalar map into a finite polynomial quotient. -/
def quotientResidueHom (M : ℕ) (J : Ideal ℤ[X]) (hM : (M : ℤ[X] ⧸ J) = 0) :
    ZMod M →+* (ℤ[X] ⧸ J) :=
  ZMod.castHom (ringChar.dvd hM) _

/-- The linear coefficient evaluation in the actual quotient ring. -/
def quotientCoeffMap (N M : ℕ) (J : Ideal ℤ[X]) (hM : (M : ℤ[X] ⧸ J) = 0) :
    (Fin (N - 1) → ZMod M) →+ (ℤ[X] ⧸ J) where
  toFun β := ∑ i : Fin (N - 1),
    (-1 : ℤ[X] ⧸ J) ^ ((i : ℕ) + 1) * quotientResidueHom M J hM (β i) *
      (Ideal.Quotient.mk J X) ^ (N - 1 - (i : ℕ))
  map_zero' := by simp
  map_add' β γ := by simp [map_add, mul_add, add_mul, Finset.sum_add_distrib]

/-- Membership of the monic polynomial is an affine equation in the coefficient map. -/
theorem steinberg_mem_iff_coeffFiber (N M : ℕ) [NeZero M] (J : Ideal ℤ[X])
    (hM : (M : ℤ[X] ⧸ J) = 0) (c : ℤ) (β : Fin (N - 1) → ZMod M) :
    steinbergCharPoly N (zmodLiftVec N M β) c ∈ J ↔
      quotientCoeffMap N M J hM β =
        -((Ideal.Quotient.mk J X) ^ N + (-1 : ℤ[X] ⧸ J) ^ N * (c : ℤ[X] ⧸ J)) := by
  have hz (i : Fin (N - 1)) :
      quotientResidueHom M J hM (β i) = ((β i).val : ℤ[X] ⧸ J) := by
    calc
      _ = quotientResidueHom M J hM ((β i).val : ZMod M) := by rw [ZMod.natCast_zmod_val]
      _ = _ := map_natCast _ _
  have hC (z : ℤ) : Ideal.Quotient.mk J (C z) = (z : ℤ[X] ⧸ J) :=
    map_intCast ((Ideal.Quotient.mk J).comp C) z
  have hf : quotientCoeffMap N M J hM β =
      ∑ i : Fin (N - 1), (-1 : ℤ[X] ⧸ J) ^ ((i : ℕ) + 1) *
        quotientResidueHom M J hM (β i) *
        (Ideal.Quotient.mk J X) ^ (N - 1 - (i : ℕ)) := rfl
  rw [hf]
  simp_rw [hz]
  simp only [← Ideal.Quotient.eq_zero_iff_mem, steinbergCharPoly, zmodLiftVec, map_add, map_pow,
    map_sum, map_mul, map_neg, map_one, hC, Int.cast_natCast]
  constructor <;> intro h <;> linear_combination h

/-- Linear combination of two elements, with integer coefficients. -/
def pairCombination {G : Type*} [AddCommGroup G] (x y : G) : (ℤ × ℤ) →+ G where
  toFun p := p.1 • x + p.2 • y
  map_zero' := by simp
  map_add' p q := by simp [add_zsmul]; abel

/-- The four-column form of the triangular moment argument. -/
theorem order_square_dvd_of_four_columns {G A B : Type*}
    [AddCommGroup G] [CommRing A] [AddCommGroup B]
    (f : G →+ A) (g : G →+ B) (hker : f.ker ≤ g.ker)
    (v₁ v₂ v₃ v₄ : G) (s : A)
    (h₃ : f v₃ = s * f v₁) (h₄ : f v₄ = s * f v₂)
    (h₂ : g v₂ = 0) (he : addOrderOf (g v₄) = addOrderOf (g v₁)) :
    addOrderOf (g v₁) ^ 2 ∣ Nat.card A := by
  let p := pairCombination v₁ v₂
  let p' := pairCombination v₃ v₄
  have hg : (f.comp p).ker ≤ (g.comp p).ker := by
    intro w hw
    exact hker hw
  have hh : (f.comp p).ker ≤ (g.comp p').ker := by
    intro w hw
    apply hker
    rw [AddMonoidHom.mem_ker] at hw ⊢
    change f (p w) = 0 at hw
    change f (p' w) = 0
    have hmul : f (p' w) = s * f (p w) := by
      simp [p, p', pairCombination, h₃, h₄, mul_add]
      ring
    rw [hmul, hw, mul_zero]
  have hp : p (1, 0) = v₁ := by simp [p, pairCombination]
  have hp2 : p (0, 1) = v₂ := by simp [p, pairCombination]
  have hp4 : p' (0, 1) = v₄ := by simp [p', pairCombination]
  simpa only [AddMonoidHom.comp_apply, hp, hp2, hp4] using
    order_square_dvd_of_kernels (f.comp p) (g.comp p) (g.comp p') hg hh
      (1, 0) (0, 1) (by simpa only [AddMonoidHom.comp_apply, hp2] using h₂)
      (by simpa only [AddMonoidHom.comp_apply, hp4, hp] using he)

/-- The signed coordinate vector evaluating to a single positive power of X. -/
def signedColumn (N M : ℕ) (i : Fin (N - 1)) : Fin (N - 1) → ZMod M :=
  Pi.single i ((-1 : ZMod M) ^ ((i : ℕ) + 1))

theorem quotientCoeffMap_signedColumn (N M : ℕ) (J : Ideal ℤ[X])
    (hM : (M : ℤ[X] ⧸ J) = 0) (i : Fin (N - 1)) :
    quotientCoeffMap N M J hM (signedColumn N M i) =
      (Ideal.Quotient.mk J X) ^ (N - 1 - (i : ℕ)) := by
  change (∑ j : Fin (N - 1),
    (-1 : ℤ[X] ⧸ J) ^ ((j : ℕ) + 1) *
      quotientResidueHom M J hM (signedColumn N M i j) *
      (Ideal.Quotient.mk J X) ^ (N - 1 - (j : ℕ))) = _
  rw [Finset.sum_eq_single i]
  · rw [signedColumn, Pi.single_eq_same]
    simp only [map_pow, map_neg, map_one]
    rcases neg_one_pow_eq_or (ℤ[X] ⧸ J) ((i : ℕ) + 1) with h | h <;> simp [h]
  · intro j _ hji
    simp [signedColumn, Pi.single_eq_of_ne hji]
  · simp

theorem frequencyPairing_signedColumn {N M : ℕ} (ξ : Fin (N - 1) → ℤ)
    (i : Fin (N - 1)) :
    frequencyPairing (M := M) ξ (signedColumn N M i) =
      (-1 : ZMod M) ^ ((i : ℕ) + 1) * (ξ i : ZMod M) := by
  change (∑ j : Fin (N - 1), signedColumn N M i j * (ξ j : ZMod M)) = _
  rw [Finset.sum_eq_single i]
  · simp [signedColumn]
  · intro j _ hji
    simp [signedColumn, Pi.single_eq_of_ne hji]
  · simp

theorem order_frequencyPairing_signedColumn {N M : ℕ} (ξ : Fin (N - 1) → ℤ)
    (i : Fin (N - 1)) :
    addOrderOf (frequencyPairing (M := M) ξ (signedColumn N M i)) =
      addOrderOf (ξ i : ZMod M) := by
  rw [frequencyPairing_signedColumn]
  rcases neg_one_pow_eq_or (ZMod M) ((i : ℕ) + 1) with h | h <;> simp [h]

/-- The index belonging to a positive power of the root. -/
def exponentIndex (N t : ℕ) (ht₀ : 0 < t) (htN : t < N) : Fin (N - 1) :=
  ⟨N - 1 - t, by omega⟩

/-- A repeated-block coefficient in a zero-vertex block is precisely the corresponding eta. -/
theorem arthurDualEmbed_at_block (a b₀ : ℕ) (η : Fin (a - 1) → ℤ)
    (k : ℕ) (u : Fin (a - 1))
    (h : k * a + u.1 < a * b₀ - 1) :
    arthurDualEmbed a b₀ η ⟨k * a + u.1, h⟩ = η u := by
  have hu : u.1 + 1 < a := by omega
  have hmod : (k * a + u.1 + 1) % a = u.1 + 1 := by
    rw [Nat.add_assoc, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hu]
  unfold arthurDualEmbed
  simp only [hmod]
  simp [u.isLt]

/-- The reduced Fourier coefficient is the Mobius combination of its unreduced transforms. -/
theorem monogenicFourierCoeff_eq_raw (N M : ℕ) [NeZero M] (c : ℤ)
    (ξ : Fin (N - 1) → ℤ) :
    monogenicFourierCoeff N M c ξ =
      ∑ d ∈ M.divisors, (μ (M / d) : ℂ) * rawIdealFourierCoeff N M d c ξ := by
  unfold monogenicFourierCoeff intReducedIdealCoeff rawIdealFourierCoeff
  simp_rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

/-- Every nonzero raw fiber on the repeated-block stratum satisfies the same square divisibility.
The argument does not require a prime-power modulus or the global Hilbert-scheme enumeration. -/
theorem arthurFiber_order_sq_dvd {a b₀ M d : ℕ} [NeZero M]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀) (hd : d ∣ M)
    (η : Fin (a - 1) → ℤ) (c : ℤ) (J : Ideal ℤ[X])
    (hJ : Nat.card (ℤ[X] ⧸ J) = d)
    (h : (∑ β : Fin (a * b₀ - 1) → ZMod M,
      if steinbergCharPoly (a * b₀) (zmodLiftVec (a * b₀) M β) c ∈ J
      then ZMod.stdAddChar (-frequencyPairing (arthurDualEmbed a b₀ η) β) else 0) ≠ 0)
    (u : Fin (a - 1)) :
    addOrderOf (η u : ZMod M) ^ 2 ∣ d := by
  let N := a * b₀
  let x := Ideal.Quotient.mk J X
  let hM := quotient_natCast_eq_zero J hJ hd
  let f := quotientCoeffMap N M J hM
  let g := frequencyPairing (M := M) (arthurDualEmbed a b₀ η)
  let y := -(x ^ N + (-1 : ℤ[X] ⧸ J) ^ N * (c : ℤ[X] ⧸ J))
  have hs : (∑ β : Fin (N - 1) → ZMod M,
      if f β = y then ZMod.stdAddChar ((-g) β) else 0) ≠ 0 := by
    simp_rw [steinberg_mem_iff_coeffFiber (a * b₀) M J hM c] at h
    simpa only [N, f, y, x, g, AddMonoidHom.neg_apply] using h
  have hkneg := ker_le_of_nonzero_fiberSum f (-g) y hs
  have hk : f.ker ≤ g.ker := by
    intro z hz
    have hz' := AddMonoidHom.mem_ker.mp (hkneg hz)
    exact AddMonoidHom.mem_ker.mpr (by simpa using hz')
  let t := a - 1 - u.1
  have ht₀ : 0 < t := by have := u.isLt; omega
  have ht : t < a := by omega
  have hN : N = (b₀ - 2) * a + 2 * a := by
    dsimp [N]
    rw [← Nat.add_mul, show b₀ - 2 + 2 = b₀ by omega, Nat.mul_comm]
  have hb₁ : (b₀ - 1) * a = (b₀ - 2) * a + a := by
    rw [← Nat.add_one_mul, show b₀ - 2 + 1 = b₀ - 1 by omega]
  let i₁ : Fin (N - 1) := ⟨(b₀ - 1) * a + u.1, by have := u.isLt; omega⟩
  let i₂ : Fin (N - 1) := ⟨(b₀ - 1) * a - 1, by omega⟩
  let i₃ : Fin (N - 1) := exponentIndex N (t + t) (by omega) (by omega)
  let i₄ : Fin (N - 1) := ⟨(b₀ - 2) * a + u.1, by have := u.isLt; omega⟩
  let v₁ := signedColumn N M i₁
  let v₂ := signedColumn N M i₂
  let v₃ := signedColumn N M i₃
  let v₄ := signedColumn N M i₄
  have hf₁ : f v₁ = x ^ t := by
    rw [show f v₁ = x ^ (N - 1 - i₁.1) from quotientCoeffMap_signedColumn N M J hM i₁]
    congr 1
    simp only [i₁, t]
    omega
  have hf₂ : f v₂ = x ^ a := by
    rw [show f v₂ = x ^ (N - 1 - i₂.1) from quotientCoeffMap_signedColumn N M J hM i₂]
    congr 1
    simp only [i₂]
    omega
  have hf₃ : f v₃ = x ^ (t + t) := by
    rw [show f v₃ = x ^ (N - 1 - i₃.1) from quotientCoeffMap_signedColumn N M J hM i₃]
    congr 1
    simp only [i₃, exponentIndex]
    omega
  have hf₄ : f v₄ = x ^ (t + a) := by
    rw [show f v₄ = x ^ (N - 1 - i₄.1) from quotientCoeffMap_signedColumn N M J hM i₄]
    congr 1
    simp only [i₄, t]
    omega
  have hi₁ : arthurDualEmbed a b₀ η i₁ = η u :=
    arthurDualEmbed_at_block a b₀ η (b₀ - 1) u _
  have hi₄ : arthurDualEmbed a b₀ η i₄ = η u :=
    arthurDualEmbed_at_block a b₀ η (b₀ - 2) u _
  have hi₂ : arthurDualEmbed a b₀ η i₂ = 0 := by
    have hpos : 0 < (b₀ - 1) * a :=
      Nat.mul_pos (by omega) (by omega)
    unfold arthurDualEmbed
    simp [i₂, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos.ne')]
  have hg₂ : g v₂ = 0 := by
    change frequencyPairing (arthurDualEmbed a b₀ η) (signedColumn N M i₂) = 0
    rw [frequencyPairing_signedColumn, hi₂]
    simp
  have horder₁ : addOrderOf (g v₁) = addOrderOf (η u : ZMod M) := by
    change addOrderOf (frequencyPairing (arthurDualEmbed a b₀ η) (signedColumn N M i₁)) = _
    rw [order_frequencyPairing_signedColumn, hi₁]
  have horder₄ : addOrderOf (g v₄) = addOrderOf (η u : ZMod M) := by
    change addOrderOf (frequencyPairing (arthurDualEmbed a b₀ η) (signedColumn N M i₄)) = _
    rw [order_frequencyPairing_signedColumn, hi₄]
  have hS := order_square_dvd_of_four_columns f g hk v₁ v₂ v₃ v₄ (x ^ t)
    (by rw [hf₃, hf₁, pow_add]) (by rw [hf₄, hf₂, pow_add]) hg₂
    (horder₄.trans horder₁.symm)
  rwa [horder₁, hJ] at hS

/-- Universal square-root support of every unreduced transform at an index dividing the grid. -/
theorem rawIdealFourierCoeff_arthur_zero (a b₀ M d : ℕ) [NeZero M]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀) (hd : d ∣ M) (hd₀ : d ≠ 0)
    (c : ℤ) (η : Fin (a - 1) → ℤ) (q r : ℕ)
    (hq : q.Prime) (hqr : q ^ r ∣ M)
    (hbad : ∃ u : Fin (a - 1), ¬ (((q : ℤ) ^ ((r + 1) / 2)) ∣ η u)) :
    rawIdealFourierCoeff (a * b₀) M d c (arthurDualEmbed a b₀ η) = 0 := by
  classical
  have hN : 1 ≤ a * b₀ := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have := finite_fourierIdealSupport (a * b₀) M hN c d hd₀
  let _ := Fintype.ofFinite (FourierIdealSupport (a * b₀) M c d)
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  apply Finset.sum_eq_zero
  intro J _
  by_contra h
  obtain ⟨u, hu⟩ := hbad
  have hsq := (arthurFiber_order_sq_dvd ha hb hd η c J.1 J.2.1 h u).trans hd
  have hdvd := modulus_dvd_natAbs_sq_of_order_sq_dvd (η u) hsq
  exact hu (primePow_half_dvd_of_dvd_sq hq hqr (η u) hdvd)

/-- The square-root modulus divisibility obstruction, for all composite ranks and all moduli. -/
theorem monogenicFourierCoeff_arthur_zero (a b₀ M : ℕ) [NeZero M]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀)
    (c : ℤ) (η : Fin (a - 1) → ℤ) (q r : ℕ)
    (hq : q.Prime) (hqr : q ^ r ∣ M)
    (hbad : ∃ u : Fin (a - 1), ¬ (((q : ℤ) ^ ((r + 1) / 2)) ∣ η u)) :
    monogenicFourierCoeff (a * b₀) M c (arthurDualEmbed a b₀ η) = 0 := by
  rw [monogenicFourierCoeff_eq_raw]
  apply Finset.sum_eq_zero
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have hd₀ : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd'
    exact NeZero.ne M hd'
  rw [rawIdealFourierCoeff_arthur_zero a b₀ M d ha hb hd' hd₀ c η q r hq hqr hbad,
    mul_zero]

end TruthMines.Results.ArthurStratificationInversion
