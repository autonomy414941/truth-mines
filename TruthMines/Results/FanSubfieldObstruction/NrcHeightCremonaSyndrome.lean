module

public import TruthMines.Results.FanSubfieldObstruction.NrcHeightCremona
public import TruthMines.Results.FanSubfieldObstruction.NrcReciprocalLift

/-!
# Recognizing reciprocal heights from NRC membership

In the normalized frame, the inverses of the five residual heights are
affine functions of one parameter. Clearing their product gives five quartic
polynomials for the syndrome. Its four required Hankel minors have degree at
most eight, so their nine evaluations over the base field certify polynomial
identities after every scalar extension.
-/
@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant
open Finset Matrix Polynomial TruthMines.ArcMatrixKernelRigidity
open HeightCremona
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

variable {K : Type*} [Field K]

private def lin {R : Type*} [CommRing R] (f : F9 →+* R) (t : R) (i : Fin 5) :=
  f (ratioIntercept i) + f (ratioSlope i) * t

private def numerator {R : Type*} [CommRing R] (f : F9 →+* R) (t : R) (j : Fin 5) :=
  ∑ p : Fin 5, f (base (pointIndex p) j) * ∏ q ∈ univ.erase p, lin f t q

private theorem numerator_map {R S : Type*} [CommRing R] [CommRing S]
    (f : F9 →+* R) (g : R →+* S) (t : R) (j : Fin 5) :
    g (numerator f t j) = numerator (g.comp f) (g t) j := by
  simp [numerator,lin]

private theorem transfer {R : Type*} [CommRing R] (φ : F9 →+* R) (t : R) (j : Fin 5) :
    Polynomial.eval₂RingHom φ t (numerator Polynomial.C Polynomial.X j) = numerator φ t j := by
  rw [numerator_map,Polynomial.eval₂RingHom_comp_C]
  have hx : Polynomial.eval₂RingHom φ t Polynomial.X = t := by
    change Polynomial.eval₂ φ t Polynomial.X = t
    simp
  rw [hx]

private theorem deg (j : Fin 5) : (numerator Polynomial.C Polynomial.X j).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  refine (natDegree_mul_le.trans ?_)
  simp only [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _q ∈ (univ : Finset (Fin 5)).erase p, 1 := by
      apply sum_le_sum
      intro q _
      unfold lin
      apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_mul_le.trans (by simp))
    _ = 4 := by simp [card_erase_of_mem]

private def baseMinor (i j k l : Fin 5) : Prop := ∀ x : F9,
  numerator (RingHom.id F9) x i * numerator (RingHom.id F9) x j =
  numerator (RingHom.id F9) x k * numerator (RingHom.id F9) x l

private def f9PowHCS (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => f9Mul (f9PowHCS a n) a

private theorem f9OfNat_powHCS (a n : Nat) : f9OfNat a ^ n = f9OfNat (f9PowHCS a n) := by
  induction n with
  | zero => exact f9OfNat_one.symm
  | succ n ih => rw [pow_succ, ih, f9OfNat_mul]; rfl

private def baseCodeHCS (u j : Nat) : Nat :=
  if u < 9 then f9PowHCS u j else if j == 4 then 1 else 0

private theorem base_eq_baseCodeHCS (u : Fin 10) (j : Fin 5) :
    base u j = f9OfNat (baseCodeHCS u.val j.val) := by
  by_cases hu : u.val < 9
  · have h1 : base u j = node ⟨u.val, hu⟩ ^ j.val := by
      simp only [base, hu, ↓reduceDIte]
      fin_cases j <;> simp [pow_zero, pow_one, sq]
    rw [h1]
    simp only [baseCodeHCS, hu, ↓reduceIte, node, fin9ToF9_eq_f9OfNat, f9OfNat_powHCS]
  · simp only [base, baseCodeHCS, hu, ↓reduceDIte, ↓reduceIte]
    fin_cases j <;> rfl

private def linCode (x i : Nat) : Nat :=
  f9Add (ratioInterceptCode i) (f9Mul (ratioSlopeCode i) x)

private def prodErase5 (f : Nat → Nat) (p : Nat) : Nat :=
  let m0 := if p == 0 then 1 else f 0
  let m1 := if p == 1 then 1 else f 1
  let m2 := if p == 2 then 1 else f 2
  let m3 := if p == 3 then 1 else f 3
  let m4 := if p == 4 then 1 else f 4
  f9Mul (f9Mul (f9Mul (f9Mul m0 m1) m2) m3) m4

private theorem prod_erase_eq_f9OfNat (g : Fin 5 → F9) (f : Nat → Nat)
    (hg : ∀ q : Fin 5, g q = f9OfNat (f q.val)) (p : Fin 5) :
    (∏ q ∈ (univ : Finset (Fin 5)).erase p, g q) = f9OfNat (prodErase5 f p.val) := by
  have hprod : (∏ q ∈ (univ : Finset (Fin 5)).erase p, g q) =
      ∏ q : Fin 5, if q = p then 1 else g q := by
    rw [← Finset.mul_prod_erase univ (fun q => if q = p then (1 : F9) else g q) (mem_univ p)]
    simp only [↓reduceIte, one_mul]
    exact prod_congr rfl fun q hq => (ite_eq_right (mem_erase.mp hq).1).symm
  rw [hprod, Fin.prod_univ_five]
  have hterm (q : Fin 5) : (if q = p then (1 : F9) else g q) =
      f9OfNat (if p.val == q.val then 1 else f q.val) := by
    by_cases hqp : q = p
    · have hb : (p.val == q.val) = true := beq_iff_eq.mpr (congrArg Fin.val hqp.symm)
      rw [ite_eq_left hqp, ite_eq_left hb, f9OfNat_one]
    · have hb : (p.val == q.val) = false := beq_false_of_ne (fun h => hqp (Fin.ext h.symm))
      rw [ite_eq_right hqp, hb, ite_eq_right (by simp), hg q]
  simp only [hterm, prodErase5, f9OfNat_mul]
  rfl

private def numeratorCode (x j : Nat) : Nat :=
  f9SumAux (fun p => f9Mul (baseCodeHCS (5 + p) j) (prodErase5 (linCode x) p)) 5

private theorem numerator_id_eq_f9OfNat (x : F9) (j : Fin 5) :
    numerator (RingHom.id F9) x j = f9OfNat (numeratorCode (f9ToNat x) j.val) := by
  unfold numerator numeratorCode
  refine f9OfNat_sum_fin _ _ fun p => ?_
  simp only [RingHom.id_apply, base_eq_baseCodeHCS, pointIndex]
  rw [prod_erase_eq_f9OfNat _ (linCode (f9ToNat x)) (fun q => by
    simp only [lin, linCode, RingHom.id_apply, ratioIntercept_eq_f9OfNat, ratioSlope_eq_f9OfNat]
    conv_lhs => rw [← f9OfNat_toNat x]
    rw [f9OfNat_mul, f9OfNat_add])]
  rw [f9OfNat_mul]

private def checkBaseMinor (i j k l : Nat) : Bool :=
  allBelow (fun x =>
    f9Mul (numeratorCode x i) (numeratorCode x j) ==
    f9Mul (numeratorCode x k) (numeratorCode x l)) 9

private theorem baseMinor_of_check {i j k l : Fin 5}
    (h : checkBaseMinor i.val j.val k.val l.val = true) : baseMinor i j k l := by
  intro x
  have hcB := allBelow_spec h (f9ToNat_lt x)
  have hc := beq_iff_eq.mp hcB
  rw [numerator_id_eq_f9OfNat, numerator_id_eq_f9OfNat, numerator_id_eq_f9OfNat,
    numerator_id_eq_f9OfNat, f9OfNat_mul, f9OfNat_mul, hc]

private theorem minor_id (φ : F9 →+* K) (t : K) (i j k l : Fin 5) (h : baseMinor i j k l) :
    numerator φ t i * numerator φ t j = numerator φ t k * numerator φ t l := by
  let n := numerator (Polynomial.C : F9 →+* F9[X]) Polynomial.X
  let p := n i*n j - n k*n l
  have zp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (ι := F9) Function.injective_id
    · intro x
      change Polynomial.eval₂RingHom (RingHom.id F9) x (n i*n j - n k*n l) = 0
      simp only [map_sub,map_mul,n,transfer]
      exact sub_eq_zero.mpr (h x)
    · have hdeg : p.natDegree ≤ 8 := by
        apply natDegree_sub_le_of_le (m := 8) (n := 8)
        · exact natDegree_mul_le.trans (Nat.add_le_add (deg i) (deg j))
        · exact natDegree_mul_le.trans (Nat.add_le_add (deg k) (deg l))
      rw [F9.card_F9]
      omega
  have he := congrArg (Polynomial.eval₂RingHom φ t) zp
  change Polynomial.eval₂RingHom φ t (n i*n j - n k*n l) = _ at he
  simp only [map_zero,map_sub,map_mul,n,transfer] at he
  exact sub_eq_zero.mp he

/-- On the full normal chart every admissible NRC lift belongs to a reciprocal height class. -/
theorem reciprocal_of_normalLift_nrc (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) (hn : LiesOnNRC (normalLift φ h)) : ReciprocalClass φ h := by
  let r := fun i => residual φ h (pointIndex i)
  let t := r 0 / r 1
  let L := lin φ t
  let d := ∏ i, L i
  obtain ⟨hr,hl⟩ := linear_ratios φ h ha hn
  have e (i : Fin 5) : r i * L i = r 0 := by
    have hi : r 0/r i = L i := hl i
    rw [← hi,mul_comm,div_mul_cancel₀ _ (hr i)]
  have hL (i : Fin 5) : L i ≠ 0 := by
    intro hz
    have he := e i
    rw [hz,mul_zero] at he
    exact hr 0 he.symm
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hL i)
  have es (j : Fin 5) : syndrome φ h j * d = r 0 * numerator φ t j := by
    rw [mapped_syndrome,numerator,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro p _
    have ep : d = L p * ∏ q ∈ univ.erase p, L q := (mul_prod_erase _ L (mem_univ p)).symm
    rw [ep, ← e p]
    change _ * r p * (_ * _) = r p * _ * (_ * _)
    ring
  have m (i j k l : Fin 5) (hg : baseMinor i j k l) :
      syndrome φ h i * syndrome φ h j = syndrome φ h k * syndrome φ h l := by
    apply mul_right_cancel₀ (mul_ne_zero hd hd)
    calc
      _ = (syndrome φ h i * d) * (syndrome φ h j * d) := by ring
      _ = (r 0 * r 0) * (numerator φ t i * numerator φ t j) := by rw [es,es]; ring
      _ = (r 0 * r 0) * (numerator φ t k * numerator φ t l) := by rw [minor_id φ t i j k l hg]
      _ = _ := by rw [show syndrome φ h k * syndrome φ h l * (d*d) =
                        (syndrome φ h k * d) * (syndrome φ h l * d) by ring,es,es]; ring
  exact reciprocalClass_of_syndrome_minors φ h ha
    (m 0 2 1 1 (baseMinor_of_check rfl))
    (m 0 3 2 1 (baseMinor_of_check rfl))
    (m 0 4 2 2 (baseMinor_of_check rfl))
    (m 2 4 3 3 (baseMinor_of_check rfl))

/-- The reciprocal classes exhaust the NRC locus among all admissible full normal lifts. -/
theorem normalLift_nrc_iff_reciprocal (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) : LiesOnNRC (normalLift φ h) ↔ ReciprocalClass φ h := by
  let : Algebra F9 K := φ.toAlgebra
  let : CharP K 3 := charP_of_injective_algebraMap
    (show Function.Injective (algebraMap F9 K) from φ.injective) 3
  exact ⟨reciprocal_of_normalLift_nrc φ h ha, fun hr => (reciprocal_has_kernel φ h hr).2.1⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
