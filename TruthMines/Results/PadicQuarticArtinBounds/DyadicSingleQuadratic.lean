module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.PadicQuarticArtinBounds.QuadraticSystemInduction
public import TruthMines.Results.PadicQuarticArtinBounds.PadicHenselNewton

/-!
# Hasse's Five-Variable Single Quadratic Form Theorem over `ℚ_[2]`

This module proves `quadraticSystemBound_padic_two_single : QuadraticSystemBound ℚ_[2] 1 4`,
establishing unconditionally that every polarized homogeneous quadratic form in `n > 4` variables
over `ℚ_[2]` admits a nontrivial zero, and consequently (via `quadraticSystemBound_of_single`)
that every system of `r` quadratic forms over `ℚ_[2]` in `n > 2r(r + 1)` variables admits a
common nontrivial zero.
-/

@[expose] public section

namespace TruthMines.Results.PadicQuarticArtinBounds

open Module

section OrthogonalDiagonalization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma PolarizedQuadForm.polar_comm (Q : PolarizedQuadForm K V) (x y : V) :
    Q.polar x y = Q.polar y x := by
  have h1 := Q.map_add_polar x y
  have h2 := Q.map_add_polar y x
  rw [add_comm y x] at h2
  linear_combination h2 - h1

lemma PolarizedQuadForm.polar_self (Q : PolarizedQuadForm K V) (x : V) :
    Q.polar x x = 2 * Q x := by
  have h1 := Q.map_add_polar x x
  have h2 : x + x = (2 : K) • x := (two_smul K x).symm
  rw [h2, Q.map_smul_sq] at h1
  linear_combination -h1

lemma PolarizedQuadForm.eval_sum_orthogonal (Q : PolarizedQuadForm K V) :
    ∀ {m : ℕ} (e : Fin m → V) (y : Fin m → K),
      (∀ i j : Fin m, i ≠ j → Q.polar (e i) (e j) = 0) →
      Q (∑ i : Fin m, y i • e i) = ∑ i : Fin m, Q (e i) * (y i) ^ 2
  | 0, _, _, _ => by simp
  | m + 1, e, y, horth => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Q.map_add_polar,
      Q.eval_sum_orthogonal (fun i => e (Fin.castSucc i)) (fun i => y (Fin.castSucc i))
        (fun i j hij => horth _ _ (Fin.castSucc_inj.not.mpr hij)),
      Q.map_smul_sq]
    have hcross :
        Q.polar (∑ i : Fin m, y (Fin.castSucc i) • e (Fin.castSucc i))
          (y (Fin.last m) • e (Fin.last m)) = 0 := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [horth (Fin.castSucc i) (Fin.last m) (Fin.castSucc_ne_last i)]
      ring
    rw [hcross]
    ring

lemma linearIndependent_of_polar_orthogonal {m : ℕ} (Q : PolarizedQuadForm K V)
    (h2 : (2 : K) ≠ 0) (e : Fin m → V)
    (hnz : ∀ i : Fin m, Q (e i) ≠ 0)
    (horth : ∀ i j : Fin m, i ≠ j → Q.polar (e i) (e j) = 0)
    {y : Fin m → K} (hsum : ∑ i : Fin m, y i • e i = 0) :
    y = 0 := by
  funext i₀
  have happ : Q.polar (e i₀) (∑ i : Fin m, y i • e i) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at happ
  have hsingle :
      (∑ i : Fin m, (Q.polar (e i₀)) (y i • e i)) = y i₀ * (2 * Q (e i₀)) := by
    rw [Finset.sum_eq_single i₀]
    · simp [map_smul, smul_eq_mul, Q.polar_self]
    · intro i _ hi
      simp [map_smul, smul_eq_mul, horth i₀ i hi.symm]
    · intro hi₀
      exact (hi₀ (Finset.mem_univ i₀)).elim
  rw [hsingle] at happ
  have hfac : 2 * Q (e i₀) ≠ 0 := mul_ne_zero h2 (hnz i₀)
  exact (mul_eq_zero.mp happ).resolve_right hfac

lemma exists_orthogonal_tuple_or_zero {n : ℕ} (hn : 4 < n)
    (Q : PolarizedQuadForm K (Fin n → K)) :
    ∀ (k : ℕ), k ≤ 5 →
      (∃ x : Fin n → K, x ≠ 0 ∧ Q x = 0) ∨
        ∃ e : Fin k → (Fin n → K),
          (∀ i : Fin k, Q (e i) ≠ 0) ∧
          (∀ i j : Fin k, i ≠ j → Q.polar (e i) (e j) = 0)
  | 0, _ => Or.inr ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, hk => by
    rcases exists_orthogonal_tuple_or_zero hn Q k (by omega) with hzero | ⟨e, hnz, horth⟩
    · exact Or.inl hzero
    · let L : List ((Fin n → K) →ₗ[K] K) := (List.finRange k).map (fun i => Q.polar (e i))
      have hlen : L.length = k := by simp [L]
      have hker_pos : 0 < finrank K (commonKer L) := by
        have h1 := finrank_le_commonKer_add L
        have h2 : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
        omega
      let b := Module.finBasis K (commonKer L)
      let w := b ⟨0, hker_pos⟩
      have hw_ne : w ≠ 0 := b.ne_zero ⟨0, hker_pos⟩
      let v : Fin n → K := w.1
      have hv_ne : v ≠ 0 := fun h => hw_ne (Subtype.ext h)
      have hv_orth : ∀ i : Fin k, Q.polar (e i) v = 0 := by
        intro i
        apply (mem_commonKer.mp w.2) (Q.polar (e i))
        simp [L]
      by_cases hQv : Q v = 0
      · exact Or.inl ⟨v, hv_ne, hQv⟩
      · refine Or.inr ⟨Fin.snoc e v, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [Fin.snoc_last] using hQv
          · simpa [Fin.snoc_castSucc] using hnz i'
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro hij; exact (hij rfl).elim
            · intro _
              simpa [Fin.snoc_last, Fin.snoc_castSucc, Q.polar_comm] using hv_orth j'
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro _
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using hv_orth i'
            · intro hij
              have hij' : i' ≠ j' := fun h => hij (by rw [h])
              simpa [Fin.snoc_castSucc] using horth i' j' hij'

end OrthogonalDiagonalization

section DyadicModEightCover

/-- The 12 explicit `{0, 1, 2}⁵` pivot patterns covering all `4,096` combinations of
`(b₃, b₄) ∈ Bool²` and `(m₀, …, m₄) ∈ {1, 3, 5, 7}⁵` modulo `8` with pivot in `{0, 1, 2}`. -/
def dyadicQuadPatterns : List (Fin 5 × (Fin 5 → ℕ)) :=
  [ (1, ![0, 1, 1, 0, 0]),
    (1, ![2, 1, 1, 0, 0]),
    (1, ![0, 1, 1, 0, 1]),
    (1, ![2, 1, 1, 0, 1]),
    (2, ![0, 0, 1, 0, 1]),
    (2, ![0, 2, 1, 0, 1]),
    (2, ![0, 0, 1, 1, 1]),
    (2, ![0, 2, 1, 1, 1]),
    (2, ![0, 0, 1, 1, 0]),
    (2, ![0, 0, 1, 1, 2]),
    (1, ![0, 1, 1, 1, 1]),
    (1, ![2, 1, 1, 1, 1]) ]

def dyadicStdCoeff (b3 b4 : Bool) (j : Fin 5 → Fin 4) (i : Fin 5) : ℕ :=
  let mult :=
    if i = 3 then (if b3 then 2 else 1)
    else if i = 4 then (if b4 then 2 else 1)
    else 1
  mult * (2 * (j i).1 + 1)

def validDyadicPattern (b3 b4 : Bool) (j : Fin 5 → Fin 4) (p : Fin 5 × (Fin 5 → ℕ)) : Bool :=
  decide (p.1.1 < 3) &&
  decide (p.2 p.1 = 1) &&
  decide ((dyadicStdCoeff b3 b4 j 0 * (p.2 0) ^ 2 +
    dyadicStdCoeff b3 b4 j 1 * (p.2 1) ^ 2 +
    dyadicStdCoeff b3 b4 j 2 * (p.2 2) ^ 2 +
    dyadicStdCoeff b3 b4 j 3 * (p.2 3) ^ 2 +
    dyadicStdCoeff b3 b4 j 4 * (p.2 4) ^ 2) % 8 = 0)

private lemma dyadicQuadPatterns_cover_curried :
    ∀ (b3 b4 : Bool) (j0 j1 j2 j3 j4 : Fin 4),
      ∃ p ∈ dyadicQuadPatterns, validDyadicPattern b3 b4 ![j0, j1, j2, j3, j4] p = true := by
  decide

lemma dyadicQuadPatterns_cover (b3 b4 : Bool) (j : Fin 5 → Fin 4) :
    ∃ p ∈ dyadicQuadPatterns,
      p.1.1 < 3 ∧ p.2 p.1 = 1 ∧
      (∑ i : Fin 5, dyadicStdCoeff b3 b4 j i * (p.2 i) ^ 2) % 8 = 0 := by
  have h := dyadicQuadPatterns_cover_curried b3 b4 (j 0) (j 1) (j 2) (j 3) (j 4)
  have hj : (![j 0, j 1, j 2, j 3, j 4] : Fin 5 → Fin 4) = j := by
    funext i; fin_cases i <;> rfl
  rw [hj] at h
  obtain ⟨p, hp, hv⟩ := h
  simp only [validDyadicPattern, Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨p, hp, hv.1.1, hv.1.2, ?_⟩
  rw [Fin.sum_univ_five]
  exact hv.2

private def tenMajorityPerms : List (Equiv.Perm (Fin 5)) :=
  [ Equiv.refl _,
    Equiv.swap 0 3, Equiv.swap 0 4,
    Equiv.swap 1 3, Equiv.swap 1 4,
    Equiv.swap 2 3, Equiv.swap 2 4,
    (Equiv.swap 0 3).trans (Equiv.swap 1 4),
    (Equiv.swap 0 3).trans (Equiv.swap 2 4),
    (Equiv.swap 1 3).trans (Equiv.swap 2 4) ]

private lemma exists_perm_majority_bool_curried :
    ∀ (b0 b1 b2 b3 b4 : Bool),
      (∃ σ ∈ tenMajorityPerms,
        ![b0, b1, b2, b3, b4] (σ 0) = false ∧
        ![b0, b1, b2, b3, b4] (σ 1) = false ∧
        ![b0, b1, b2, b3, b4] (σ 2) = false) ∨
      (∃ σ ∈ tenMajorityPerms,
        ![b0, b1, b2, b3, b4] (σ 0) = true ∧
        ![b0, b1, b2, b3, b4] (σ 1) = true ∧
        ![b0, b1, b2, b3, b4] (σ 2) = true) := by
  decide

lemma exists_perm_majority_bool (b : Fin 5 → Bool) :
    (∃ σ : Equiv.Perm (Fin 5), b (σ 0) = false ∧ b (σ 1) = false ∧ b (σ 2) = false) ∨
    (∃ σ : Equiv.Perm (Fin 5), b (σ 0) = true ∧ b (σ 1) = true ∧ b (σ 2) = true) := by
  have h := exists_perm_majority_bool_curried (b 0) (b 1) (b 2) (b 3) (b 4)
  have hb : (![b 0, b 1, b 2, b 3, b 4] : Fin 5 → Bool) = b := by
    funext i; fin_cases i <;> rfl
  rw [hb] at h
  rcases h with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
  · exact Or.inl ⟨σ, hσ⟩
  · exact Or.inr ⟨σ, hσ⟩

end DyadicModEightCover

section DyadicQuadraticZero

lemma norm_le_one_eighth_of_eight_dvd {x : ℤ_[2]} (h : (8 : ℤ_[2]) ∣ x) :
    ‖x‖ ≤ (1 / 8 : ℝ) := by
  rcases h with ⟨d, rfl⟩
  have h8 : (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 := by norm_num
  have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
  have hd : ‖d‖ ≤ 1 := PadicInt.norm_le_one d
  rw [h8, norm_mul, norm_pow, h2]
  linarith

lemma dyadic_unit_appr3_odd (u : ℤ_[2]) (hu : ‖u‖ = 1) :
    ∃ j : Fin 4, u.appr 3 = 2 * j.1 + 1 ∧ (8 : ℤ_[2]) ∣ (u - ((2 * j.1 + 1 : ℕ) : ℤ_[2])) := by
  have hlt : u.appr 3 < 8 := by simpa using PadicInt.appr_lt u 3
  have hdvd : (8 : ℤ_[2]) ∣ (u - (u.appr 3 : ℤ_[2])) := by
    have h := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 3 u)
    have h8 : (((2 : ℕ) : ℤ_[2]) ^ 3) = (8 : ℤ_[2]) := by norm_num
    rwa [h8] at h
  have hodd : u.appr 3 % 2 = 1 := by
    by_contra heven
    have hmod0 : u.appr 3 % 2 = 0 := by omega
    have h2_nat : 2 ∣ u.appr 3 := Nat.dvd_of_mod_eq_zero hmod0
    rcases h2_nat with ⟨k, hk⟩
    rcases hdvd with ⟨d, hd⟩
    have hu_div2 : (2 : ℤ_[2]) ∣ u := by
      refine ⟨4 * d + (k : ℤ_[2]), ?_⟩
      have hcast : ((u.appr 3 : ℕ) : ℤ_[2]) = 2 * (k : ℤ_[2]) := by
        rw [hk]; push_cast; ring
      linear_combination hd + hcast
    rcases hu_div2 with ⟨q, hq⟩
    have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
    have hq_le : ‖q‖ ≤ 1 := PadicInt.norm_le_one q
    have hu_le : ‖u‖ ≤ (1 / 2 : ℝ) := by
      rw [hq, norm_mul, h2]; linarith
    linarith
  have hj_lt : u.appr 3 / 2 < 4 := by omega
  have heq : 2 * (u.appr 3 / 2) + 1 = u.appr 3 := by omega
  refine ⟨⟨u.appr 3 / 2, hj_lt⟩, ?_, ?_⟩
  · exact heq.symm
  · simpa [heq] using hdvd

lemma exists_std_dyadic_diag_zero (b3 b4 : Bool) (u : Fin 5 → ℤ_[2])
    (hu : ∀ i, ‖u i‖ = 1) :
    ∃ z : Fin 5 → ℤ_[2], z ≠ 0 ∧
      (u 0 * (z 0) ^ 2 + u 1 * (z 1) ^ 2 + u 2 * (z 2) ^ 2 +
        (if b3 then (2 : ℤ_[2]) else 1) * u 3 * (z 3) ^ 2 +
        (if b4 then (2 : ℤ_[2]) else 1) * u 4 * (z 4) ^ 2) = 0 := by
  choose j hj_eq hj_dvd using fun i => dyadic_unit_appr3_odd (u i) (hu i)
  obtain ⟨⟨piv, w⟩, _, hpiv_lt, hwpiv, hmod8⟩ := dyadicQuadPatterns_cover b3 b4 j
  dsimp only [] at hpiv_lt hwpiv hmod8
  let c : Fin 5 → ℤ_[2] := fun i =>
    if i = 3 then (if b3 then 2 else 1) * u 3
    else if i = 4 then (if b4 then 2 else 1) * u 4
    else u i
  have hc_sum : ∀ z : Fin 5 → ℤ_[2],
      ∑ i : Fin 5, c i * (z i) ^ 2 =
        u 0 * (z 0) ^ 2 + u 1 * (z 1) ^ 2 + u 2 * (z 2) ^ 2 +
        (if b3 then (2 : ℤ_[2]) else 1) * u 3 * (z 3) ^ 2 +
        (if b4 then (2 : ℤ_[2]) else 1) * u 4 * (z 4) ^ 2 := by
    intro z
    rw [Fin.sum_univ_five]
    simp [c, mul_assoc]
  have hc_piv_eq : c piv = u piv := by
    have hne3 : piv ≠ 3 := fun h => by subst h; exact absurd hpiv_lt (by decide)
    have hne4 : piv ≠ 4 := fun h => by subst h; exact absurd hpiv_lt (by decide)
    simp [c, hne3, hne4]
  have hc_piv_norm : ‖c piv‖ = 1 := by rw [hc_piv_eq]; exact hu piv
  have h8_dvd_sum : (8 : ℤ_[2]) ∣ ∑ i : Fin 5, c i * ((w i : ℕ) : ℤ_[2]) ^ 2 := by
    let c_nat : Fin 5 → ℕ := dyadicStdCoeff b3 b4 j
    have hterm_dvd : ∀ i : Fin 5,
        (8 : ℤ_[2]) ∣ (c i - (c_nat i : ℤ_[2])) * ((w i : ℕ) : ℤ_[2]) ^ 2 := by
      intro i
      refine dvd_mul_of_dvd_left ?_ _
      fin_cases i
      · simpa [c, c_nat, dyadicStdCoeff] using hj_dvd 0
      · simpa [c, c_nat, dyadicStdCoeff] using hj_dvd 1
      · simpa [c, c_nat, dyadicStdCoeff] using hj_dvd 2
      · dsimp [c, c_nat, dyadicStdCoeff]
        have h3 : (((if b3 then 2 else 1) * (2 * (j 3).1 + 1) : ℕ) : ℤ_[2]) =
            (if b3 then (2 : ℤ_[2]) else 1) * ((2 * (j 3).1 + 1 : ℕ) : ℤ_[2]) := by
          cases b3 <;> push_cast <;> ring
        rw [h3, ← mul_sub]
        exact dvd_mul_of_dvd_right (hj_dvd 3) _
      · dsimp [c, c_nat, dyadicStdCoeff]
        have h4 : (((if b4 then 2 else 1) * (2 * (j 4).1 + 1) : ℕ) : ℤ_[2]) =
            (if b4 then (2 : ℤ_[2]) else 1) * ((2 * (j 4).1 + 1 : ℕ) : ℤ_[2]) := by
          cases b4 <;> push_cast <;> ring
        rw [h4, ← mul_sub]
        exact dvd_mul_of_dvd_right (hj_dvd 4) _
    have hdiff_dvd :
        (8 : ℤ_[2]) ∣
          (∑ i : Fin 5, c i * ((w i : ℕ) : ℤ_[2]) ^ 2) -
          (∑ i : Fin 5, (c_nat i : ℤ_[2]) * ((w i : ℕ) : ℤ_[2]) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      simpa [sub_mul] using hterm_dvd i
    have hnat_dvd : (8 : ℤ_[2]) ∣ ∑ i : Fin 5, (c_nat i : ℤ_[2]) * ((w i : ℕ) : ℤ_[2]) ^ 2 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod8
      refine ⟨(q : ℤ_[2]), ?_⟩
      have hcast :
          (∑ i : Fin 5, (c_nat i : ℤ_[2]) * ((w i : ℕ) : ℤ_[2]) ^ 2) =
          ((∑ i : Fin 5, c_nat i * (w i) ^ 2 : ℕ) : ℤ_[2]) := by
        push_cast; rfl
      rw [hcast, hq]
      push_cast; ring
    have hadd := dvd_add hdiff_dvd hnat_dvd
    simpa using hadd
  let wZ : Fin 5 → ℤ_[2] := fun i => ((w i : ℕ) : ℤ_[2])
  let S_rest : ℤ_[2] := ∑ i ∈ Finset.univ.erase piv, c i * (wZ i) ^ 2
  have hsplit : (∑ i : Fin 5, c i * (wZ i) ^ 2) = c piv + S_rest := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
    have hwp : wZ piv = 1 := by simp [wZ, hwpiv]
    rw [hwp]; ring
  have hunit : IsUnit (c piv) := PadicInt.isUnit_iff.mpr hc_piv_norm
  obtain ⟨u_piv, hu_piv⟩ := hunit
  let target : ℤ_[2] := -(↑(u_piv⁻¹) : ℤ_[2]) * S_rest
  have htarget_dvd : (8 : ℤ_[2]) ∣ (target - 1) := by
    have h1 : target - 1 = -(↑(u_piv⁻¹) : ℤ_[2]) * (c piv + S_rest) := by
      have hmul : (↑(u_piv⁻¹) : ℤ_[2]) * c piv = 1 := by
        rw [← hu_piv]; exact Units.inv_mul u_piv
      dsimp [target]
      linear_combination hmul
    rw [h1, ← hsplit]
    exact dvd_mul_of_dvd_right h8_dvd_sum _
  obtain ⟨z_piv, hz_piv⟩ :=
    exists_sq_eq_of_norm_sub_one_le target (norm_le_one_eighth_of_eight_dvd htarget_dvd)
  have hz_piv_ne : z_piv ≠ 0 := by
    intro hz0
    have ht0 : target = 0 := by rw [← hz_piv, hz0]; ring
    have hnorm_le := norm_le_one_eighth_of_eight_dvd htarget_dvd
    rw [ht0, zero_sub, norm_neg, norm_one] at hnorm_le
    linarith
  let z : Fin 5 → ℤ_[2] := Function.update wZ piv z_piv
  refine ⟨z, ?_, ?_⟩
  · intro hz
    apply hz_piv_ne
    have := congr_fun hz piv
    simpa [z] using this
  · rw [← hc_sum z, ← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
    have hz_at_piv : z piv = z_piv := Function.update_self piv z_piv wZ
    have hz_rest :
        ∑ i ∈ Finset.univ.erase piv, c i * (z i) ^ 2 = S_rest := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ piv := Finset.ne_of_mem_erase hi
      simp [z, Function.update_of_ne hne]
    rw [hz_at_piv, hz_rest, hz_piv]
    have hmul : c piv * (↑(u_piv⁻¹) : ℤ_[2]) = 1 := by
      rw [← hu_piv]; exact Units.mul_inv u_piv
    dsimp [target]
    linear_combination -S_rest * hmul

lemma exists_general_dyadic_unit_diag_zero (b : Fin 5 → Bool) (u : Fin 5 → ℤ_[2])
    (hu : ∀ i, ‖u i‖ = 1) :
    ∃ z : Fin 5 → ℤ_[2], z ≠ 0 ∧
      ∑ i : Fin 5, (if b i then (2 : ℤ_[2]) else 1) * u i * (z i) ^ 2 = 0 := by
  have haux :
      ∀ (b' : Fin 5 → Bool),
        (∃ σ : Equiv.Perm (Fin 5), b' (σ 0) = false ∧ b' (σ 1) = false ∧ b' (σ 2) = false) →
        ∃ z : Fin 5 → ℤ_[2], z ≠ 0 ∧
          ∑ i : Fin 5, (if b' i then (2 : ℤ_[2]) else 1) * u i * (z i) ^ 2 = 0 := by
    rintro b' ⟨σ, h0, h1, h2⟩
    obtain ⟨w, hw0, hw_sum⟩ :=
      exists_std_dyadic_diag_zero (b' (σ 3)) (b' (σ 4)) (fun i => u (σ i)) (fun i => hu (σ i))
    let z : Fin 5 → ℤ_[2] := fun j => w (σ.symm j)
    refine ⟨z, ?_, ?_⟩
    · intro hz
      apply hw0
      funext i
      have := congr_fun hz (σ i)
      simpa [z] using this
    · rw [← Equiv.sum_comp σ]
      have hsimp : ∀ i : Fin 5, z (σ i) = w i := fun i => by simp [z]
      simp_rw [hsimp]
      rw [Fin.sum_univ_five]
      simpa [h0, h1, h2, mul_assoc] using hw_sum
  rcases exists_perm_majority_bool b with hfalse | ⟨σ, h0, h1, h2⟩
  · exact haux b hfalse
  · let b_flip : Fin 5 → Bool := fun i => !b i
    have hflip_perm :
        ∃ σ : Equiv.Perm (Fin 5),
          b_flip (σ 0) = false ∧ b_flip (σ 1) = false ∧ b_flip (σ 2) = false :=
      ⟨σ, by simp [b_flip, h0], by simp [b_flip, h1], by simp [b_flip, h2]⟩
    obtain ⟨w, hw0, hw_sum⟩ := haux b_flip hflip_perm
    let z : Fin 5 → ℤ_[2] := fun i => (if b i then (1 : ℤ_[2]) else 2) * w i
    refine ⟨z, ?_, ?_⟩
    · intro hz
      apply hw0
      funext i
      have hi : (if b i then (1 : ℤ_[2]) else 2) * w i = 0 := congr_fun hz i
      have hfac_ne : (if b i then (1 : ℤ_[2]) else 2) ≠ 0 := by
        cases b i <;> norm_num
      exact (mul_eq_zero.mp hi).resolve_left hfac_ne
    · have h2_factor :
          (∑ i : Fin 5, (if b i then (2 : ℤ_[2]) else 1) * u i * (z i) ^ 2) =
          2 * (∑ i : Fin 5, (if b_flip i then (2 : ℤ_[2]) else 1) * u i * (w i) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [z, b_flip]
        rcases Bool.dichotomy (b i) with hb | hb <;> simp [hb] <;> ring
      rw [h2_factor, hw_sum, mul_zero]

lemma dyadic_coeff_decomp (c : ℚ_[2]) (hc : c ≠ 0) :
    ∃ (k : ℤ) (b : Bool) (u : ℤ_[2]),
      ‖u‖ = 1 ∧
      (2 : ℚ_[2]) ^ (-k) ≠ 0 ∧
      ∀ z : ℤ_[2],
        c * ((2 : ℚ_[2]) ^ (-k) * (z : ℚ_[2])) ^ 2 =
          (((if b then (2 : ℤ_[2]) else 1) * u * z ^ 2 : ℤ_[2]) : ℚ_[2]) := by
  let v : ℤ := c.valuation
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have hc_norm : ‖c‖ = (2 : ℝ) ^ (-v) := by
    simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hc)
  let u_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v) * c
  have hu_norm : ‖u_q‖ = 1 := by
    rw [norm_mul, norm_zpow, h2_norm, hc_norm, inv_zpow,
      inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  let u : ℤ_[2] := ⟨u_q, le_of_eq hu_norm⟩
  have hu_unit_norm : ‖u‖ = 1 := by
    rw [← PadicInt.norm_coe]; exact hu_norm
  have hc_eq : c = (2 : ℚ_[2]) ^ v * (u : ℚ_[2]) := by
    change c = (2 : ℚ_[2]) ^ v * ((2 : ℚ_[2]) ^ (-v) * c)
    rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
  let k : ℤ := v / 2
  let b : Bool := decide (v % 2 = 1)
  have hv_split : v + (-k + -k) = v % 2 := by
    dsimp [k]; omega
  refine ⟨k, b, u, hu_unit_norm, zpow_ne_zero (-k) h2_ne, fun z => ?_⟩
  have hpow :
      (2 : ℚ_[2]) ^ v * ((2 : ℚ_[2]) ^ (-k)) ^ 2 = (2 : ℚ_[2]) ^ (v % 2) := by
    rw [sq, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, hv_split]
  calc c * ((2 : ℚ_[2]) ^ (-k) * (z : ℚ_[2])) ^ 2
      = ((2 : ℚ_[2]) ^ v * ((2 : ℚ_[2]) ^ (-k)) ^ 2) * (u : ℚ_[2]) * (z : ℚ_[2]) ^ 2 := by
          rw [hc_eq]; ring
    _ = (2 : ℚ_[2]) ^ (v % 2) * (u : ℚ_[2]) * (z : ℚ_[2]) ^ 2 := by rw [hpow]
    _ = (((if b then (2 : ℤ_[2]) else 1) * u * z ^ 2 : ℤ_[2]) : ℚ_[2]) := by
          rcases Int.emod_two_eq_zero_or_one v with h0 | h1
          · have hb : b = false := by simp [b, h0]
            rw [hb, h0, zpow_zero]
            push_cast; ring
          · have hb : b = true := by simp [b, h1]
            rw [hb, h1, zpow_one]
            push_cast; rfl

/-- **Hasse's Five-Variable Dyadic Quadratic Form Theorem**:
every polarized quadratic form on `Fin n → ℚ_[2]` with `n > 4` admits a nontrivial zero. -/
theorem quadraticSystemBound_padic_two_single : QuadraticSystemBound ℚ_[2] 1 4 := by
  intro n hn Q
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  rcases exists_orthogonal_tuple_or_zero hn (Q 0) 5 (le_refl 5) with ⟨x, hx0, hxQ⟩ | ⟨e, hnz, horth⟩
  · exact ⟨x, hx0, fun j => by fin_cases j; exact hxQ⟩
  · choose k b u hu_norm hscale_ne hdecomp using fun i : Fin 5 => dyadic_coeff_decomp (Q 0 (e i)) (hnz i)
    obtain ⟨z, hz0, hz_sum⟩ := exists_general_dyadic_unit_diag_zero b u hu_norm
    let y : Fin 5 → ℚ_[2] := fun i => (2 : ℚ_[2]) ^ (-k i) * (z i : ℚ_[2])
    have hy_ne : y ≠ 0 := by
      intro hy
      apply hz0
      funext i
      have hi : (2 : ℚ_[2]) ^ (-k i) * (z i : ℚ_[2]) = 0 := congr_fun hy i
      have hzi : (z i : ℚ_[2]) = 0 := (mul_eq_zero.mp hi).resolve_left (hscale_ne i)
      exact Subtype.ext (by simpa using hzi)
    let x : Fin n → ℚ_[2] := ∑ i : Fin 5, y i • e i
    refine ⟨x, ?_, ?_⟩
    · intro hx
      exact hy_ne (linearIndependent_of_polar_orthogonal (Q 0) h2_ne e hnz horth hx)
    · intro j
      fin_cases j
      dsimp [x]
      rw [(Q 0).eval_sum_orthogonal e y horth]
      have hsum_eq :
          (∑ i : Fin 5, Q 0 (e i) * (y i) ^ 2) =
          (((∑ i : Fin 5, (if b i then (2 : ℤ_[2]) else 1) * u i * (z i) ^ 2 : ℤ_[2]) : ℚ_[2])) := by
        have hzero :
            (∑ i : Fin 5, Q 0 (e i) * (y i) ^ 2) =
            ∑ i : Fin 5, (((if b i then (2 : ℤ_[2]) else 1) * u i * (z i) ^ 2 : ℤ_[2]) : ℚ_[2]) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa [y] using hdecomp i (z i)
        rw [hzero, Fin.sum_univ_five, Fin.sum_univ_five]
        push_cast
        rfl
      rw [hsum_eq, hz_sum, PadicInt.coe_zero]

/-- **Unconditional `r`-Quadratic-Form Bound over `ℚ_[2]`**:
every system of `r` polarized quadratic forms over `ℚ_[2]` in `n > 2r(r + 1)` variables admits a
common nontrivial zero. -/
theorem quadraticSystemBound_padic_two (r : ℕ) :
    QuadraticSystemBound ℚ_[2] r (2 * r * (r + 1)) :=
  quadraticSystemBound_of_single quadraticSystemBound_padic_two_single r

end DyadicQuadraticZero

end TruthMines.Results.PadicQuarticArtinBounds
