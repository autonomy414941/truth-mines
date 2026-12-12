import TruthMines.FanSubfieldObstruction.NrcRationalTangents
import TruthMines.FanSubfieldObstruction.NrcRationalLines
import TruthMines.FanSubfieldObstruction.NrcConjugateClassification

/-!
# Classification and parent rigidity of the base-field apolar Hankel locus

Let `normalLift φ h` be an eleven-arc lift of the full rational normal quartic
ten-arc over `GF(9)` to `PG(5, K)` over an arbitrary extension field `K`.
Suppose its `3 × 3` Hankel syndrome matrix annihilates a nonzero base-field
vector `q : Fin 3 → F9`:

1. None of the 45 split `GF(9)`-rational binary quadratics can occur: no eleven-arc
   lift has syndrome in the span of two base-field point evaluations.
2. The 10 repeated-root `GF(9)`-rational quadratics place `h` in the projective
   height class of one of the ten rational-tangent lines `rationalTangentHeight φ p t`
   (`t ∉ φ(GF(9))`), which have Hankel rank two, do not lie on a normal rational
   curve, and have trivial degree-two Chowdhury left kernel.
3. The 36 irreducible `GF(9)`-rational quadratics place `h` in the projective
   height class of one of the 36 conjugate secants `quadraticHeight φ l c t`
   (`t ∉ φ(GF(9))`), where parent rank drop occurs if and only if `t` cancels a
   pole (`ReciprocalClass φ h ↔ LiesOnNRC (normalLift φ h)`).

Consequently, across the entire base-field apolar locus over every extension field
`K`, parent Chowdhury deficiency is equivalent to `ReciprocalClass` and to `LiesOnNRC`.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def GMat : Matrix (Fin 10) (Fin 5) F9 := base

private def invBlock (d : Fin 252) (i j : Fin 5) : F9 :=
  node (Fin.ofNat 9 (Data.inverse (25 * d.val + 5 * i.val + j.val)))

private def leftInvBlock : Matrix (Fin 5) (Fin 10) F9 := fun j u =>
  if h : u.val < 5 then invBlock 0 j ⟨u.val, h⟩ else 0

private def rightInvBlock : Matrix (Fin 10) (Fin 5) F9 := fun u j =>
  if 5 ≤ u.val then invBlock 251 j ⟨u.val - 5, by omega⟩ else 0

private theorem self_dual_G : GMatᵀ * GMat = 0 := by decide +kernel

private theorem block_id_G : GMat * leftInvBlock + rightInvBlock * GMatᵀ = 1 := by
  decide +kernel

private def avoidTwo (u₁ u₂ : Fin 10) (m : Fin 6) : Fin 10 :=
  (((List.finRange 10).filter (fun u => decide (u ≠ u₁ ∧ u ≠ u₂))).getD m.val 0)

private theorem avoidTwo_inj : ∀ u₁ u₂ : Fin 10,
    Function.Injective (avoidTwo u₁ u₂) := by decide +kernel

private theorem avoidTwo_ne : ∀ (u₁ u₂ : Fin 10) (m : Fin 6),
    avoidTwo u₁ u₂ m ≠ u₁ ∧ avoidTwo u₁ u₂ m ≠ u₂ := by decide +kernel

private theorem exists_node_eq : ∀ r : F9, ∃ u : Fin 9, node u = r := by decide +kernel

private theorem base_affine_pow : ∀ (u : Fin 9) (j : Fin 5),
    base u.castSucc j = (node u) ^ j.val := by decide +kernel

variable {K : Type*} [Field K]

private theorem syndrome_eq_zero_iff (φ : F9 →+* K) (h : Fin 10 → K) :
    syndrome φ h = 0 ↔ ∃ c : Fin 5 → K, ∀ u : Fin 10, h u = ∑ j : Fin 5, c j * φ (base u j) := by
  have htr : GMatᵀ.map φ = (GMat.map φ)ᵀ := rfl
  constructor
  · intro hz
    have he := congrArg (fun M : Matrix (Fin 10) (Fin 10) F9 => M.map φ) block_id_G
    have hm : GMat.map φ * leftInvBlock.map φ + rightInvBlock.map φ * (GMat.map φ)ᵀ = 1 := by
      change ((GMat * leftInvBlock + rightInvBlock * GMatᵀ).map φ) =
        (1 : Matrix (Fin 10) (Fin 10) F9).map φ at he
      have hAdd (A B : Matrix (Fin 10) (Fin 10) F9) :
          (A + B).map φ = A.map φ + B.map φ := by
        apply Matrix.ext; intro i j; exact map_add φ (A i j) (B i j)
      rw [hAdd, Matrix.map_mul, Matrix.map_mul, htr] at he
      simpa using he
    have hrec : (GMat.map φ).mulVec ((leftInvBlock.map φ).mulVec h) +
        (rightInvBlock.map φ).mulVec (syndrome φ h) = h := by
      change (GMat.map φ).mulVec ((leftInvBlock.map φ).mulVec h) +
        (rightInvBlock.map φ).mulVec ((GMat.map φ)ᵀ.mulVec h) = h
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hm, Matrix.one_mulVec]
    rw [hz, Matrix.mulVec_zero, add_zero] at hrec
    refine ⟨(leftInvBlock.map φ).mulVec h, fun u => ?_⟩
    have hu := (congrFun hrec u).symm
    rw [hu]
    change (∑ j : Fin 5, φ (base u j) * (leftInvBlock.map φ).mulVec h j) = _
    exact sum_congr rfl fun j _ => mul_comm _ _
  · rintro ⟨c, hc⟩
    have he := congrArg (fun M : Matrix (Fin 5) (Fin 5) F9 => M.map φ) self_dual_G
    have hsd : (GMat.map φ)ᵀ * GMat.map φ = 0 := by
      simpa only [Matrix.map_mul, htr, Matrix.map_zero, map_zero] using he
    have hh : h = (GMat.map φ).mulVec c := by
      funext u
      rw [hc u]
      change (∑ j : Fin 5, c j * φ (base u j)) = ∑ j : Fin 5, φ (base u j) * c j
      exact sum_congr rfl fun j _ => mul_comm _ _
    change (GMat.map φ)ᵀ.mulVec h = 0
    rw [hh, Matrix.mulVec_mulVec, hsd, Matrix.zero_mulVec]

/-- Proportional syndromes with a nonzero scalar characterize `SameHeightClass`. -/
theorem sameHeightClass_of_syndrome_smul (φ : F9 →+* K) {h g : Fin 10 → K}
    {a : K} (ha : a ≠ 0) (hs : syndrome φ h = a • syndrome φ g) :
    SameHeightClass φ h g := by
  have hdiff : syndrome φ (fun u => h u - a * g u) = 0 := by
    funext j
    have he := congrFun hs j
    change (∑ u : Fin 10, φ (base u j) * (h u - a * g u)) = 0
    change (∑ u : Fin 10, φ (base u j) * h u) = a * ∑ u : Fin 10, φ (base u j) * g u at he
    simp only [mul_sub, sum_sub_distrib, mul_sum] at he ⊢
    have hmul : (∑ u : Fin 10, φ (base u j) * (a * g u)) =
        ∑ u : Fin 10, a * (φ (base u j) * g u) :=
      sum_congr rfl fun u _ => by ring
    rw [hmul, he, sub_self]
  obtain ⟨c, hc⟩ := (syndrome_eq_zero_iff φ _).mp hdiff
  refine ⟨a, ha, c, ?_⟩
  funext u
  have hu := hc u
  change h u = a * g u + ∑ j : Fin 5, c j * φ (base u j)
  linear_combination hu

/-- No eleven-arc lift of the rational normal quartic has syndrome in the span of
two rational point evaluations; this excludes all 45 split `GF(9)`-rational apolar quadratics. -/
theorem two_rational_syndromes_excluded (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) (u₁ u₂ : Fin 10) (a₁ a₂ : K) :
    syndrome φ h ≠ fun j => a₁ * φ (base u₁ j) + a₂ * φ (base u₂ j) := by
  classical
  intro he
  let w : Fin 10 → K := fun u =>
    (if u = u₁ then a₁ else 0) + (if u = u₂ then a₂ else 0)
  have hsw : syndrome φ w = fun j => a₁ * φ (base u₁ j) + a₂ * φ (base u₂ j) := by
    funext j
    change (∑ u : Fin 10, φ (base u j) * w u) = _
    simp only [w, mul_add, sum_add_distrib, mul_ite, mul_zero]
    simp [mul_comm]
  have hdiff : syndrome φ (fun u => h u - w u) = 0 := by
    funext j
    change (∑ u : Fin 10, φ (base u j) * (h u - w u)) = 0
    have hj : syndrome φ h j = syndrome φ w j := by rw [he, hsw]
    change (∑ u : Fin 10, φ (base u j) * h u) = ∑ u : Fin 10, φ (base u j) * w u at hj
    simp only [mul_sub, sum_sub_distrib, hj, sub_self]
  obtain ⟨c, hc⟩ := (syndrome_eq_zero_iff φ _).mp hdiff
  let idx := avoidTwo u₁ u₂
  let M : Matrix (Fin 6) (Fin 6) K :=
    Matrix.of (fun r : Fin 6 => normalLift φ h (idx r).succ)
  have hdet : M.det ≠ 0 := ha _ ((Fin.succ_injective 10).comp (avoidTwo_inj u₁ u₂))
  let v : Fin 6 → K := Fin.cons 1 (-c)
  have hker : M.mulVec v = 0 := by
    funext r
    change (∑ j : Fin 6, normalLift φ h (idx r).succ j * v j) = 0
    rw [Fin.sum_univ_succ]
    simp only [normalLift, Fin.cons_zero, Fin.cons_succ, v, Pi.neg_apply,
      mul_one, mul_neg, sum_neg_distrib]
    obtain ⟨hne1, hne2⟩ := avoidTwo_ne u₁ u₂ r
    have hw0 : w (idx r) = 0 := by simp [w, idx, hne1, hne2]
    have hcr := hc (idx r)
    rw [hw0, sub_zero] at hcr
    rw [hcr]
    have hcomm : (∑ j : Fin 5, c j * φ (base (idx r) j)) =
        ∑ j : Fin 5, φ (base (idx r) j) * c j :=
      sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm, add_neg_cancel]
  exact one_ne_zero (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hker) 0)

/-- Order-two linear recurrence on five-syndromes induced by `X² + l X + c`. -/
abbrev ApolarRecurrence {R : Type*} [CommRing R] (φ : F9 →+* R) (l c : F9)
    (s : Fin 5 → R) : Prop :=
  ∀ i : Fin 3,
    φ c * s ⟨i.val, by omega⟩ + φ l * s ⟨i.val + 1, by omega⟩ +
      s ⟨i.val + 2, by omega⟩ = 0

private theorem eq_zero_of_apolarRecurrence (φ : F9 →+* K) (l c : F9)
    {d : Fin 5 → K} (hr : ApolarRecurrence φ l c d) (h0 : d 0 = 0) (h1 : d 1 = 0) :
    ∀ j : Fin 5, d j = 0 := by
  have h2 : d 2 = 0 := by
    have e := hr 0
    change φ c * d 0 + φ l * d 1 + d 2 = 0 at e
    simpa [h0, h1] using e
  have h3 : d 3 = 0 := by
    have e := hr 1
    change φ c * d 1 + φ l * d 2 + d 3 = 0 at e
    simpa [h1, h2] using e
  have h4 : d 4 = 0 := by
    have e := hr 2
    change φ c * d 2 + φ l * d 3 + d 4 = 0 at e
    simpa [h2, h3] using e
  intro j
  fin_cases j <;> assumption

private theorem syndrome_span_of_recurrence (φ : F9 →+* K) (l c : F9)
    (g₀ g₁ : Fin 10 → F9)
    (hr₀ : ApolarRecurrence (.id F9) l c (syndrome (.id F9) g₀))
    (hr₁ : ApolarRecurrence (.id F9) l c (syndrome (.id F9) g₁))
    (hdet : syndrome (.id F9) g₀ 0 * syndrome (.id F9) g₁ 1 -
      syndrome (.id F9) g₀ 1 * syndrome (.id F9) g₁ 0 ≠ 0)
    {s : Fin 5 → K} (hrs : ApolarRecurrence φ l c s) :
    ∃ α β : K, ∀ j : Fin 5,
      s j = α * φ (syndrome (.id F9) g₀ j) + β * φ (syndrome (.id F9) g₁ j) := by
  let z₀ := syndrome (.id F9) g₀
  let z₁ := syndrome (.id F9) g₁
  let Δ := φ (z₀ 0 * z₁ 1 - z₀ 1 * z₁ 0)
  have hΔ : Δ ≠ 0 := (map_ne_zero φ).mpr hdet
  let α := (s 0 * φ (z₁ 1) - s 1 * φ (z₁ 0)) / Δ
  let β := (φ (z₀ 0) * s 1 - φ (z₀ 1) * s 0) / Δ
  let d : Fin 5 → K := fun j => s j - α * φ (z₀ j) - β * φ (z₁ j)
  have hd_rec : ApolarRecurrence φ l c d := by
    intro i
    have es := hrs i
    have e0 := congrArg φ (hr₀ i)
    have e1 := congrArg φ (hr₁ i)
    simp only [RingHom.id_apply, map_add, map_mul, map_zero] at e0 e1
    dsimp [d, z₀, z₁]
    linear_combination es - α * e0 - β * e1
  have hd0 : d 0 = 0 := by
    apply mul_right_cancel₀ hΔ
    dsimp [d, α, β]
    rw [sub_mul, sub_mul, mul_comm ((s 0 * φ (z₁ 1) - s 1 * φ (z₁ 0)) / Δ),
      mul_assoc, div_mul_cancel₀ _ hΔ,
      mul_comm ((φ (z₀ 0) * s 1 - φ (z₀ 1) * s 0) / Δ),
      mul_assoc, div_mul_cancel₀ _ hΔ, zero_mul]
    dsimp [Δ]
    rw [map_sub, map_mul, map_mul]
    ring
  have hd1 : d 1 = 0 := by
    apply mul_right_cancel₀ hΔ
    dsimp [d, α, β]
    rw [sub_mul, sub_mul, mul_comm ((s 0 * φ (z₁ 1) - s 1 * φ (z₁ 0)) / Δ),
      mul_assoc, div_mul_cancel₀ _ hΔ,
      mul_comm ((φ (z₀ 0) * s 1 - φ (z₀ 1) * s 0) / Δ),
      mul_assoc, div_mul_cancel₀ _ hΔ, zero_mul]
    dsimp [Δ]
    rw [map_sub, map_mul, map_mul]
    ring
  refine ⟨α, β, fun j => ?_⟩
  have hdj := eq_zero_of_apolarRecurrence φ l c hd_rec hd0 hd1 j
  dsimp [d, z₀, z₁] at hdj
  linear_combination hdj

private theorem map_base_syndrome (φ : F9 →+* K) (g : Fin 10 → F9) (j : Fin 5) :
    φ (syndrome (.id F9) g j) = syndrome φ (fun u => φ (g u)) j := by
  change φ (∑ u : Fin 10, base u j * g u) = ∑ u : Fin 10, φ (base u j) * φ (g u)
  simp [map_sum, map_mul]

private theorem base_pencil_class (φ : F9 →+* K) {h : Fin 10 → K}
    (ha : IsArc (normalLift φ h)) (g₀ g₁ : Fin 10 → F9) (α β : K)
    (hs : ∀ j : Fin 5,
      syndrome φ h j = α * φ (syndrome (.id F9) g₀ j) + β * φ (syndrome (.id F9) g₁ j)) :
    ∃ t : K, (∀ x : F9, t ≠ φ x) ∧
      SameHeightClass φ h (fun u => φ (g₀ u) + t * φ (g₁ u)) := by
  have ha0 : α ≠ 0 := by
    intro hα
    by_cases hβ : β = 0
    · apply two_rational_syndromes_excluded φ h ha 0 0 0 0
      funext j
      simpa [hα, hβ] using hs j
    · have hsmul : syndrome φ h = β • syndrome φ (fun u => φ (g₁ u)) := by
        funext j
        rw [hs j, hα, zero_mul, zero_add, map_base_syndrome, Pi.smul_apply, smul_eq_mul]
      have hclass := sameHeightClass_of_syndrome_smul φ hβ hsmul
      exact no_subfield_normalLift_arc φ g₁
        ((height_class_invariants φ hclass).1.mp ha)
  let t := β / α
  have hsmul : syndrome φ h = α • syndrome φ (fun u => φ (g₀ u) + t * φ (g₁ u)) := by
    funext j
    rw [hs j, map_base_syndrome, map_base_syndrome]
    change α * (∑ u : Fin 10, φ (base u j) * φ (g₀ u)) +
        β * (∑ u : Fin 10, φ (base u j) * φ (g₁ u)) =
      α * ∑ u : Fin 10, φ (base u j) * (φ (g₀ u) + t * φ (g₁ u))
    have hβt : α * t = β := mul_div_cancel₀ β ha0
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    calc
      β * (φ (base u j) * φ (g₁ u)) = (α * t) * (φ (base u j) * φ (g₁ u)) := by rw [hβt]
      _ = α * (φ (base u j) * (t * φ (g₁ u))) := by ring
  have hclass := sameHeightClass_of_syndrome_smul φ ha0 hsmul
  refine ⟨t, ?_, hclass⟩
  intro x hx
  have hsub : (fun u => φ (g₀ u) + t * φ (g₁ u)) = fun u => φ (g₀ u + x * g₁ u) := by
    funext u
    simp [hx]
  exact no_subfield_normalLift_arc φ (fun u => g₀ u + x * g₁ u)
    (hsub ▸ (height_class_invariants φ hclass).1.mp ha)

private theorem monic_quadratic_trichotomy : ∀ l c : F9,
    (∃ u₁ u₂ : Fin 9, u₁ ≠ u₂ ∧
      ApolarRecurrence (.id F9) l c (syndrome (.id F9) (Pi.single u₁.castSucc 1)) ∧
      ApolarRecurrence (.id F9) l c (syndrome (.id F9) (Pi.single u₂.castSucc 1)) ∧
      syndrome (.id F9) (Pi.single u₁.castSucc 1) 0 *
        syndrome (.id F9) (Pi.single u₂.castSucc 1) 1 -
      syndrome (.id F9) (Pi.single u₁.castSucc 1) 1 *
        syndrome (.id F9) (Pi.single u₂.castSucc 1) 0 ≠ 0) ∨
    (∃ p : Fin 9,
      ApolarRecurrence (.id F9) l c
        (syndrome (.id F9) (rationalTangentDirection p.castSucc false)) ∧
      ApolarRecurrence (.id F9) l c
        (syndrome (.id F9) (rationalTangentDirection p.castSucc true)) ∧
      syndrome (.id F9) (rationalTangentDirection p.castSucc false) 0 *
        syndrome (.id F9) (rationalTangentDirection p.castSucc true) 1 -
      syndrome (.id F9) (rationalTangentDirection p.castSucc false) 1 *
        syndrome (.id F9) (rationalTangentDirection p.castSucc true) 0 ≠ 0) ∨
    ((∀ x : F9, x ^ 2 + l * x + c ≠ 0) ∧
      ApolarRecurrence (.id F9) l c
        (syndrome (.id F9) (quadraticDirection l c false)) ∧
      ApolarRecurrence (.id F9) l c
        (syndrome (.id F9) (quadraticDirection l c true)) ∧
      syndrome (.id F9) (quadraticDirection l c false) 0 *
        syndrome (.id F9) (quadraticDirection l c true) 1 -
      syndrome (.id F9) (quadraticDirection l c false) 1 *
        syndrome (.id F9) (quadraticDirection l c true) 0 ≠ 0) := by
  intro l
  fin_cases l <;> decide +kernel

/-- Structural dichotomy of every admissible full normal ten-arc lift whose Hankel
matrix admits a nonzero base-field apolar vector: split rational apolar quadratics
are impossible, and every admissible height belongs either to one of the 10
rational-tangent lines or to one of the 36 conjugate secants. -/
theorem rational_apolar_dichotomy (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) (q : Fin 3 → F9)
    (hq : ∃ k : Fin 3, q k ≠ 0)
    (hap : (hankel φ h).mulVec (fun k => φ (q k)) = 0) :
    (∃ (p : Fin 10) (t : K), (∀ x : F9, t ≠ φ x) ∧
      SameHeightClass φ h (rationalTangentHeight φ p t)) ∨
    (∃ (l c : F9) (t : K), (∀ x : F9, x ^ 2 + l * x + c ≠ 0) ∧
      (∀ x : F9, t ≠ φ x) ∧ SameHeightClass φ h (quadraticHeight φ l c t)) := by
  let s := syndrome φ h
  have row_eq (i : Fin 3) :
      s ⟨i.val, by omega⟩ * φ (q 0) +
        s ⟨i.val + 1, by omega⟩ * φ (q 1) +
        s ⟨i.val + 2, by omega⟩ * φ (q 2) = 0 := by
    have hi := congrFun hap i
    simpa [s, hankel, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hi
  by_cases hq2 : q 2 = 0
  · by_cases hq1 : q 1 = 0
    · have hq0 : q 0 ≠ 0 := by
        obtain ⟨k, hk⟩ := hq
        fin_cases k
        · exact hk
        · exact False.elim (hk hq1)
        · exact False.elim (hk hq2)
      have hφ0 : φ (q 0) ≠ 0 := (map_ne_zero φ).mpr hq0
      have hs0 : s 0 = 0 := by
        have e := row_eq 0
        simp only [hq1, hq2, map_zero, mul_zero, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hφ0
      have hs1 : s 1 = 0 := by
        have e := row_eq 1
        simp only [hq1, hq2, map_zero, mul_zero, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hφ0
      have hs2 : s 2 = 0 := by
        have e := row_eq 2
        simp only [hq1, hq2, map_zero, mul_zero, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hφ0
      have hcomb : ∀ j : Fin 5,
          syndrome φ h j =
            (-s 3) * φ (syndrome (.id F9) (rationalTangentDirection 9 false) j) +
              s 4 * φ (syndrome (.id F9) (rationalTangentDirection 9 true) j) := by
        have htc : syndrome (.id F9) (rationalTangentDirection 9 false) = ![0, 0, 0, -1, 0] :=
          tangent_syndrome (.id F9) 0
        have htl : syndrome (.id F9) (rationalTangentDirection 9 true) = ![0, 0, 0, 0, 1] := by
          decide +kernel
        intro j
        rw [htc, htl]
        change s j = _
        fin_cases j
        · simp [hs0]
        · simp [hs1]
        · simp [hs2]
        · simp
        · simp
      obtain ⟨t, ht, hclass⟩ := base_pencil_class φ ha
        (rationalTangentDirection 9 false) (rationalTangentDirection 9 true) (-s 3) (s 4) hcomb
      exact Or.inl ⟨9, t, ht, hclass⟩
    · exfalso
      let r : F9 := -q 0 / q 1
      obtain ⟨u, hu⟩ := exists_node_eq r
      have hφ1 : φ (q 1) ≠ 0 := (map_ne_zero φ).mpr hq1
      have hq0_rel : φ (q 0) = -φ r * φ (q 1) := by
        have hbase : q 0 = -r * q 1 := by
          dsimp [r]
          rw [neg_div, neg_neg, div_mul_cancel₀ _ hq1]
        simpa only [map_mul, map_neg] using congrArg φ hbase
      have step (i : Fin 3) : s ⟨i.val + 1, by omega⟩ = φ r * s ⟨i.val, by omega⟩ := by
        have e := row_eq i
        rw [hq2, map_zero, mul_zero, add_zero, hq0_rel] at e
        apply mul_right_cancel₀ hφ1
        linear_combination e
      have hs1 : s 1 = φ r * s 0 := step 0
      have hs2 : s 2 = (φ r) ^ 2 * s 0 := by
        calc s 2 = φ r * s 1 := step 1
          _ = (φ r) ^ 2 * s 0 := by rw [hs1]; ring
      have hs3 : s 3 = (φ r) ^ 3 * s 0 := by
        calc s 3 = φ r * s 2 := step 2
          _ = (φ r) ^ 3 * s 0 := by rw [hs2]; ring
      apply two_rational_syndromes_excluded φ h ha u.castSucc 9 (s 0) (s 4 - (φ r) ^ 4 * s 0)
      funext j
      rw [base_affine_pow u j, hu, map_pow]
      change s j = _
      fin_cases j
      · simp [base]
      · simp [base, hs1, mul_comm]
      · simp [base, hs2, mul_comm]
      · simp [base, hs3, mul_comm]
      · simp [base]; ring
  · let l : F9 := q 1 / q 2
    let c : F9 := q 0 / q 2
    have hφ2 : φ (q 2) ≠ 0 := (map_ne_zero φ).mpr hq2
    have hrec : ApolarRecurrence φ l c s := by
      intro i
      have e := row_eq i
      have hq1_eq : φ (q 1) = φ l * φ (q 2) := by
        have hb : q 1 = l * q 2 := (div_mul_cancel₀ (q 1) hq2).symm
        simpa only [map_mul] using congrArg φ hb
      have hq0_eq : φ (q 0) = φ c * φ (q 2) := by
        have hb : q 0 = c * q 2 := (div_mul_cancel₀ (q 0) hq2).symm
        simpa only [map_mul] using congrArg φ hb
      rw [hq0_eq, hq1_eq] at e
      apply mul_right_cancel₀ hφ2
      simpa [mul_zero] using (show (φ c * s ⟨i.val, by omega⟩ +
        φ l * s ⟨i.val + 1, by omega⟩ + s ⟨i.val + 2, by omega⟩) * φ (q 2) = 0 by
        linear_combination e)
    rcases monic_quadratic_trichotomy l c with hsplit | hdouble | hirred
    · exfalso
      obtain ⟨u₁, u₂, _, hr₀, hr₁, hdet⟩ := hsplit
      obtain ⟨α, β, hcomb⟩ := syndrome_span_of_recurrence φ l c _ _ hr₀ hr₁ hdet hrec
      have hsingle (u : Fin 10) (j : Fin 5) :
          syndrome (.id F9) (Pi.single u 1) j = base u j := by
        change (∑ i : Fin 10, base i j * (Pi.single u 1 : Fin 10 → F9) i) = base u j
        simp [Pi.single_apply]
      apply two_rational_syndromes_excluded φ h ha u₁.castSucc u₂.castSucc α β
      funext j
      simpa [s, hsingle] using hcomb j
    · obtain ⟨p, hr₀, hr₁, hdet⟩ := hdouble
      obtain ⟨α, β, hcomb⟩ := syndrome_span_of_recurrence φ l c _ _ hr₀ hr₁ hdet hrec
      obtain ⟨t, ht, hclass⟩ := base_pencil_class φ ha
        (rationalTangentDirection p.castSucc false)
        (rationalTangentDirection p.castSucc true) α β hcomb
      exact Or.inl ⟨p.castSucc, t, ht, hclass⟩
    · obtain ⟨hirr, hr₀, hr₁, hdet⟩ := hirred
      obtain ⟨α, β, hcomb⟩ := syndrome_span_of_recurrence φ l c _ _ hr₀ hr₁ hdet hrec
      obtain ⟨t, ht, hclass⟩ := base_pencil_class φ ha
        (quadraticDirection l c false) (quadraticDirection l c true) α β hcomb
      exact Or.inr ⟨l, c, t, hirr, ht, hclass⟩

/-- Statement of parent Chowdhury rigidity across the entire base-field apolar
Hankel locus over an arbitrary extension field `K` of `GF(9)`. -/
def RationalApolarRigidity.Statement (K : Type*) [Field K] : Prop :=
  ∀ (φ : F9 →+* K) (h : Fin 10 → K), IsArc (normalLift φ h) →
    ∀ (q : Fin 3 → F9), (∃ k : Fin 3, q k ≠ 0) →
      (hankel φ h).mulVec (fun k => φ (q k)) = 0 →
        (((∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧
          ∃ C, C.card = 5 ∧ y C ≠ 0) ↔ ReciprocalClass φ h) ∧
        ((∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧
          ∃ C, C.card = 5 ∧ y C ≠ 0) ↔ LiesOnNRC (normalLift φ h)))

/-- Over every extension field `K` of `GF(9)`, any admissible full normal ten-arc
lift whose Hankel syndrome matrix annihilates a nonzero base-field vector has a
nontrivial degree-two Chowdhury left kernel if and only if it belongs to a
reciprocal class, and if and only if it lies on a normal rational curve. -/
theorem rational_apolar_height_rigidity : RationalApolarRigidity.Statement K := by
  intro φ h ha q hq hap
  have hrec_nrc : ReciprocalClass φ h ↔ LiesOnNRC (normalLift φ h) :=
    (normalLift_nrc_iff_reciprocal φ h ha).symm
  suffices hmain : (∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧
      ∃ C, C.card = 5 ∧ y C ≠ 0) ↔ ReciprocalClass φ h by
    exact ⟨hmain, hmain.trans hrec_nrc⟩
  rcases rational_apolar_dichotomy φ h ha q hq hap with
    ⟨p, t, ht, hclass⟩ | ⟨l, c, t, hirr, ht, hclass⟩
  · obtain ⟨_, _, hnot_rec, _, hnot_par⟩ := rational_tangents_classification φ p t ht h hclass
    constructor
    · intro ⟨y, hy, hC⟩
      exact False.elim (hnot_par ⟨y, hC, hy⟩)
    · intro hr
      exact False.elim (hnot_rec hr)
  · obtain ⟨_, hrec_pole, _, hpar_pole⟩ :=
      conjugate_secants_classification φ l c hirr t ht h hclass
    have hswap : (∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
        (∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧
          InChowdhuryLeftKernel (normalLift φ h) 2 y) := by
      simp only [and_comm]
    exact hswap.trans (hpar_pole.trans hrec_pole.symm)

end TruthMines.FanSubfieldObstruction.NrcSecant
