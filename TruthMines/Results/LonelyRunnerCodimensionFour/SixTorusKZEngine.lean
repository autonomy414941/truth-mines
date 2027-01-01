module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusKZMod5
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusDAGNodes

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Soundness of the `d = 6 → 5 → 4 → 3 → 2` Korkine–Zolotarev Ellipsoid DAG on `𝕋^6`

Connects the pure-`Nat`/`Int` kernel-checked certificate shards (`SixTorusCertAll`,
`SixTorusDAGNodes`) to the real/integer Korkine–Zolotarev dual nearest-plane theory
(`SixTorusKZLinearAlgebra`, `SixTorusKZSoundness`) and `𝔽_5`-projective pruning soundness
(`SixTorusKZMod5`), proving (`sixTorus_kz_dag_main`) that every right-invertible `2 × 6` integer
generator matrix `u` whose mod-`5` reduction has pairwise non-proportional columns and whose
generated `2`-subtorus `U = subtorusFromGenerators u ⊆ (ℝ/ℤ)^6` avoids the loneliness-`1/5` closed
box (`¬ ∃ x ∈ U, ∀ j, 1 / 5 ≤ distInt (x j)`) is a signed coordinate permutation
(`IsSignedCoordPerm U g2Subtorus`) of the `G_2` root subtorus `g2Subtorus`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators Matrix

open TruthMines.LonelyRunnerCodimensionThree

/-! ### Section 1: Primitive Sign Normalization, Biased Decoders, and `𝔽_5` Column Helpers -/

private lemma isPrimitiveIntVec_neg {d : ℕ} {c : Fin d → ℤ} (hc : IsPrimitiveIntVec c) :
    IsPrimitiveIntVec (-c) := by
  refine ⟨fun h0 ↦ hc.1 (neg_eq_zero.mp h0), fun g v hgv ↦ ?_⟩
  have hc_eq : c = g • (-v) := by
    ext i
    have hi : -c i = g * v i := congrFun hgv i
    change c i = g * (-v i)
    linarith
  exact hc.2 g (-v) hc_eq

private def LexPos3 (v : Fin 3 → ℤ) : Prop :=
  0 ≤ v 2 ∧ (v 2 = 0 → 0 ≤ v 1) ∧ (v 2 = 0 ∧ v 1 = 0 → 0 < v 0)

private def LexPos4 (v : Fin 4 → ℤ) : Prop :=
  0 ≤ v 3 ∧ (v 3 = 0 → 0 ≤ v 2) ∧ (v 3 = 0 ∧ v 2 = 0 → 0 ≤ v 1) ∧
  (v 3 = 0 ∧ v 2 = 0 ∧ v 1 = 0 → 0 < v 0)

private def LexPos5 (v : Fin 5 → ℤ) : Prop :=
  0 ≤ v 4 ∧ (v 4 = 0 → 0 ≤ v 3) ∧ (v 4 = 0 ∧ v 3 = 0 → 0 ≤ v 2) ∧
  (v 4 = 0 ∧ v 3 = 0 ∧ v 2 = 0 → 0 ≤ v 1) ∧
  (v 4 = 0 ∧ v 3 = 0 ∧ v 2 = 0 ∧ v 1 = 0 → 0 < v 0)

private lemma lexPos3_or_neg {v : Fin 3 → ℤ} (hv : v ≠ 0) :
    LexPos3 v ∨ LexPos3 (-v) := by
  rcases lt_trichotomy (v 2) 0 with h2lt | h20 | h2gt
  · right; refine ⟨by simp; omega, fun h ↦ ?_, fun h ↦ ?_⟩ <;> (simp at h; omega)
  · rcases lt_trichotomy (v 1) 0 with h1lt | h10 | h1gt
    · right; refine ⟨by simp [h20], fun _ ↦ by simp; omega, fun h ↦ ?_⟩; simp at h; omega
    · have h0nz : v 0 ≠ 0 := by
        intro h00; apply hv; ext i; fin_cases i <;> assumption
      rcases lt_or_gt_of_ne h0nz with h0lt | h0gt
      · right; refine ⟨by simp [h20], fun _ ↦ by simp [h10], fun _ ↦ by simp; omega⟩
      · left; exact ⟨by omega, fun _ ↦ by omega, fun _ ↦ h0gt⟩
    · left; refine ⟨by omega, fun _ ↦ by omega, fun h ↦ by omega⟩
  · left; refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩

private lemma lexPos4_or_neg {v : Fin 4 → ℤ} (hv : v ≠ 0) :
    LexPos4 v ∨ LexPos4 (-v) := by
  rcases lt_trichotomy (v 3) 0 with h3lt | h30 | h3gt
  · right
    refine ⟨by simp; omega, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> (simp at h; omega)
  · rcases lt_trichotomy (v 2) 0 with h2lt | h20 | h2gt
    · right
      refine ⟨by simp [h30], fun _ ↦ by simp; omega, fun h ↦ ?_, fun h ↦ ?_⟩ <;> (simp at h; omega)
    · rcases lt_trichotomy (v 1) 0 with h1lt | h10 | h1gt
      · right
        refine ⟨by simp [h30], fun _ ↦ by simp [h20], fun _ ↦ by simp; omega, fun h ↦ ?_⟩
        simp at h; omega
      · have h0nz : v 0 ≠ 0 := by
          intro h00; apply hv; ext i; fin_cases i <;> assumption
        rcases lt_or_gt_of_ne h0nz with h0lt | h0gt
        · right
          refine ⟨by simp [h30], fun _ ↦ by simp [h20], fun _ ↦ by simp [h10], fun _ ↦ by simp; omega⟩
        · left; exact ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ h0gt⟩
      · left; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun h ↦ by omega⟩
    · left; refine ⟨by omega, fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · left; refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩

private lemma lexPos5_or_neg {v : Fin 5 → ℤ} (hv : v ≠ 0) :
    LexPos5 v ∨ LexPos5 (-v) := by
  rcases lt_trichotomy (v 4) 0 with h4lt | h40 | h4gt
  · right
    refine ⟨by simp; omega, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> (simp at h; omega)
  · rcases lt_trichotomy (v 3) 0 with h3lt | h30 | h3gt
    · right
      refine ⟨by simp [h40], fun _ ↦ by simp; omega, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (simp at h; omega)
    · rcases lt_trichotomy (v 2) 0 with h2lt | h20 | h2gt
      · right
        refine ⟨by simp [h40], fun _ ↦ by simp [h30], fun _ ↦ by simp; omega, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (simp at h; omega)
      · rcases lt_trichotomy (v 1) 0 with h1lt | h10 | h1gt
        · right
          refine ⟨by simp [h40], fun _ ↦ by simp [h30], fun _ ↦ by simp [h20],
            fun _ ↦ by simp; omega, fun h ↦ ?_⟩
          simp at h; omega
        · have h0nz : v 0 ≠ 0 := by
            intro h00; apply hv; ext i; fin_cases i <;> assumption
          rcases lt_or_gt_of_ne h0nz with h0lt | h0gt
          · right
            refine ⟨by simp [h40], fun _ ↦ by simp [h30], fun _ ↦ by simp [h20],
              fun _ ↦ by simp [h10], fun _ ↦ by simp; omega⟩
          · left
            exact ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ h0gt⟩
        · left
          refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun h ↦ by omega⟩
      · left
        refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · left
      refine ⟨by omega, fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · left
    refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩

private lemma biasLinear_abs_spec {lii ci shi : Nat}
    (hlii : lii ≤ 2048) (hci : inZBSmall ci = true) (hshi : inZBShift shi = true) :
    (biasAbs (Nat.sub (Nat.add (Nat.mul lii ci) shi) (Nat.mul ZB lii)) : ℤ) =
      |(lii : ℤ) * zbToInt ci + zbToInt shi| := by
  have hc_abs := inZBSmall_spec hci
  have hs_abs := inZBShift_spec hshi
  rw [biasAbs_spec]
  congr 1
  unfold zbToInt at hc_abs hs_abs ⊢
  rw [abs_le] at hc_abs hs_abs
  have hZB : ZB = 51200000 := rfl
  simp only [nat_sub_eq, nat_add_eq, nat_mul_eq]
  have hci_ge : ZB - 2048 ≤ ci := by omega
  have hmul_ge : lii * (ZB - 2048) ≤ lii * ci := Nat.mul_le_mul_left lii hci_ge
  have hmul_id : lii * (ZB - 2048) + lii * 2048 = ZB * lii := by
    rw [← Nat.mul_add, Nat.mul_comm]; rfl
  have hl2048 : lii * 2048 ≤ 2048 * 2048 := Nat.mul_le_mul_right 2048 hlii
  have hge : ZB * lii ≤ lii * ci + shi := by omega
  rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  ring

private lemma inZBSmall_sub_ZB2 {x : Nat} (hx : inZBSmall x = true) :
    inZBSmall (Nat.sub ZB2 x) = true ∧ zbToInt (Nat.sub ZB2 x) = -zbToInt x := by
  have hZB : ZB = 51200000 := rfl
  have hZB2 : ZB2 = 102400000 := rfl
  unfold inZBSmall at hx ⊢
  rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at hx ⊢
  simp only [nat_sub_eq, nat_add_eq] at hx ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  unfold zbToInt
  rw [Nat.cast_sub (by omega)]
  rw [hZB, hZB2]; push_cast; ring

private lemma vec6ToZB_eq_some {v : Vec6} {vz : Vec6ZB} (h : vec6ToZB v = some vz) :
    (inZBSmall vz.a0 = true ∧ zbToInt vz.a0 = v.a0) ∧
    (inZBSmall vz.a1 = true ∧ zbToInt vz.a1 = v.a1) ∧
    (inZBSmall vz.a2 = true ∧ zbToInt vz.a2 = v.a2) ∧
    (inZBSmall vz.a3 = true ∧ zbToInt vz.a3 = v.a3) ∧
    (inZBSmall vz.a4 = true ∧ zbToInt vz.a4 = v.a4) ∧
    (inZBSmall vz.a5 = true ∧ zbToInt vz.a5 = v.a5) := by
  unfold vec6ToZB at h
  cases h0 : intToZB v.a0 <;> rw [h0] at h; · cases h
  cases h1 : intToZB v.a1 <;> rw [h1] at h; · cases h
  cases h2 : intToZB v.a2 <;> rw [h2] at h; · cases h
  cases h3 : intToZB v.a3 <;> rw [h3] at h; · cases h
  cases h4 : intToZB v.a4 <;> rw [h4] at h; · cases h
  cases h5 : intToZB v.a5 <;> rw [h5] at h; · cases h
  injection h with hvz; subst hvz
  exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h2,
    intToZB_eq_some h3, intToZB_eq_some h4, intToZB_eq_some h5⟩

private lemma mat4ToZB_eq_some {M : Mat4x4} {Mz : Mat4x4ZB} (h : mat4ToZB M = some Mz) :
    let rowSpec (v : Vec4) (c : Col4Nat) : Prop :=
      (inZBSmall c.r0 = true ∧ zbToInt c.r0 = v.a0) ∧
      (inZBSmall c.r1 = true ∧ zbToInt c.r1 = v.a1) ∧
      (inZBSmall c.r2 = true ∧ zbToInt c.r2 = v.a2) ∧
      (inZBSmall c.r3 = true ∧ zbToInt c.r3 = v.a3)
    rowSpec M.r0 Mz.r0 ∧ rowSpec M.r1 Mz.r1 ∧ rowSpec M.r2 Mz.r2 ∧ rowSpec M.r3 Mz.r3 := by
  have hconv : ∀ {v : Vec4} {c : Col4Nat},
      (match intToZB v.a0, intToZB v.a1, intToZB v.a2, intToZB v.a3 with
       | some x0, some x1, some x2, some x3 => some (Col4Nat.mk x0 x1 x2 x3)
       | _, _, _, _ => none) = some c →
      (inZBSmall c.r0 = true ∧ zbToInt c.r0 = v.a0) ∧
      (inZBSmall c.r1 = true ∧ zbToInt c.r1 = v.a1) ∧
      (inZBSmall c.r2 = true ∧ zbToInt c.r2 = v.a2) ∧
      (inZBSmall c.r3 = true ∧ zbToInt c.r3 = v.a3) := by
    intro v c hc
    cases h0 : intToZB v.a0 <;> rw [h0] at hc; · cases hc
    cases h1 : intToZB v.a1 <;> rw [h1] at hc; · cases hc
    cases h2 : intToZB v.a2 <;> rw [h2] at hc; · cases hc
    cases h3 : intToZB v.a3 <;> rw [h3] at hc; · cases hc
    injection hc with hce; subst hce
    exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h2, intToZB_eq_some h3⟩
  unfold mat4ToZB at h
  dsimp only at h
  split at h
  · rename_i r0 r1 r2 r3 hr0 hr1 hr2 hr3
    injection h with hMz; subst hMz
    exact ⟨hconv hr0, hconv hr1, hconv hr2, hconv hr3⟩
  · cases h

private lemma mat3ToZB_eq_some {M : Mat3x3} {Mz : Mat3x3ZB} (h : mat3ToZB M = some Mz) :
    let rowSpec (v : Vec3) (c : Col3Nat) : Prop :=
      (inZBSmall c.r0 = true ∧ zbToInt c.r0 = v.a0) ∧
      (inZBSmall c.r1 = true ∧ zbToInt c.r1 = v.a1) ∧
      (inZBSmall c.r2 = true ∧ zbToInt c.r2 = v.a2)
    rowSpec M.r0 Mz.r0 ∧ rowSpec M.r1 Mz.r1 ∧ rowSpec M.r2 Mz.r2 := by
  have hconv : ∀ {v : Vec3} {c : Col3Nat},
      (match intToZB v.a0, intToZB v.a1, intToZB v.a2 with
       | some x0, some x1, some x2 => some (Col3Nat.mk x0 x1 x2)
       | _, _, _ => none) = some c →
      (inZBSmall c.r0 = true ∧ zbToInt c.r0 = v.a0) ∧
      (inZBSmall c.r1 = true ∧ zbToInt c.r1 = v.a1) ∧
      (inZBSmall c.r2 = true ∧ zbToInt c.r2 = v.a2) := by
    intro v c hc
    cases h0 : intToZB v.a0 <;> rw [h0] at hc; · cases hc
    cases h1 : intToZB v.a1 <;> rw [h1] at hc; · cases hc
    cases h2 : intToZB v.a2 <;> rw [h2] at hc; · cases hc
    injection hc with hce; subst hce
    exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h2⟩
  unfold mat3ToZB at h
  dsimp only at h
  split at h
  · rename_i r0 r1 r2 hr0 hr1 hr2
    injection h with hMz; subst hMz
    exact ⟨hconv hr0, hconv hr1, hconv hr2⟩
  · cases h

private lemma toNatSOS5_eq_some {s : SOS5} {ns : NatSOS5}
    (hpos : ∀ k : Fin 5, 1 ≤ s.L.toMat k k) (h : toNatSOS5 s = some ns) :
    ns.S = s.S ∧ ns.a0 = s.al0 ∧ ns.a1 = s.al1 ∧ ns.a2 = s.al2 ∧ ns.a3 = s.al3 ∧ ns.a4 = s.al4 ∧
    (1 ≤ ns.l00 ∧ ns.l00 ≤ 2048 ∧ (ns.l00 : ℤ) = s.L.toMat 0 0) ∧
    (1 ≤ ns.l11 ∧ ns.l11 ≤ 2048 ∧ (ns.l11 : ℤ) = s.L.toMat 1 1) ∧
    (1 ≤ ns.l22 ∧ ns.l22 ≤ 2048 ∧ (ns.l22 : ℤ) = s.L.toMat 2 2) ∧
    (1 ≤ ns.l33 ∧ ns.l33 ≤ 2048 ∧ (ns.l33 : ℤ) = s.L.toMat 3 3) ∧
    (1 ≤ ns.l44 ∧ ns.l44 ≤ 2048 ∧ (ns.l44 : ℤ) = s.L.toMat 4 4) ∧
    (inZBSmall ns.l01 = true ∧ zbToInt ns.l01 = s.L.toMat 0 1) ∧
    (inZBSmall ns.l02 = true ∧ zbToInt ns.l02 = s.L.toMat 0 2) ∧
    (inZBSmall ns.l03 = true ∧ zbToInt ns.l03 = s.L.toMat 0 3) ∧
    (inZBSmall ns.l04 = true ∧ zbToInt ns.l04 = s.L.toMat 0 4) ∧
    (inZBSmall ns.l12 = true ∧ zbToInt ns.l12 = s.L.toMat 1 2) ∧
    (inZBSmall ns.l13 = true ∧ zbToInt ns.l13 = s.L.toMat 1 3) ∧
    (inZBSmall ns.l14 = true ∧ zbToInt ns.l14 = s.L.toMat 1 4) ∧
    (inZBSmall ns.l23 = true ∧ zbToInt ns.l23 = s.L.toMat 2 3) ∧
    (inZBSmall ns.l24 = true ∧ zbToInt ns.l24 = s.L.toMat 2 4) ∧
    (inZBSmall ns.l34 = true ∧ zbToInt ns.l34 = s.L.toMat 3 4) := by
  unfold toNatSOS5 at h
  split at h
  · rename_i l01 l02 l03 l04 l12 l13 l14 l23 l24 l34
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    split at h; · cases h
    rename_i hdiag
    injection h with hns; subst hns
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, nat_ble_iff] at hdiag
    rcases hdiag with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0a, hd0b⟩, hd1a⟩, hd1b⟩, hd2a⟩, hd2b⟩, hd3a⟩, hd3b⟩, hd4a⟩, hd4b⟩
    have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3; have hp4 := hpos 4
    simp only [Mat5x5.toMat, Vec5.toFin, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hp3 hp4
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
      intToZB_eq_some h01, intToZB_eq_some h02, intToZB_eq_some h03, intToZB_eq_some h04,
      intToZB_eq_some h12, intToZB_eq_some h13, intToZB_eq_some h14,
      intToZB_eq_some h23, intToZB_eq_some h24, intToZB_eq_some h34⟩
    · exact ⟨hd0a, hd0b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd1a, hd1b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd2a, hd2b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd3a, hd3b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd4a, hd4b, Int.natAbs_of_nonneg (by omega)⟩
  · cases h

private lemma toNatSOS4_eq_some {s : SOS4} {ns : NatSOS4}
    (hpos : ∀ k : Fin 4, 1 ≤ s.L.toMat k k) (h : toNatSOS4 s = some ns) :
    ns.S = s.S ∧ ns.a0 = s.al0 ∧ ns.a1 = s.al1 ∧ ns.a2 = s.al2 ∧ ns.a3 = s.al3 ∧
    (1 ≤ ns.l00 ∧ ns.l00 ≤ 2048 ∧ (ns.l00 : ℤ) = s.L.toMat 0 0) ∧
    (1 ≤ ns.l11 ∧ ns.l11 ≤ 2048 ∧ (ns.l11 : ℤ) = s.L.toMat 1 1) ∧
    (1 ≤ ns.l22 ∧ ns.l22 ≤ 2048 ∧ (ns.l22 : ℤ) = s.L.toMat 2 2) ∧
    (1 ≤ ns.l33 ∧ ns.l33 ≤ 2048 ∧ (ns.l33 : ℤ) = s.L.toMat 3 3) ∧
    (inZBSmall ns.l01 = true ∧ zbToInt ns.l01 = s.L.toMat 0 1) ∧
    (inZBSmall ns.l02 = true ∧ zbToInt ns.l02 = s.L.toMat 0 2) ∧
    (inZBSmall ns.l03 = true ∧ zbToInt ns.l03 = s.L.toMat 0 3) ∧
    (inZBSmall ns.l12 = true ∧ zbToInt ns.l12 = s.L.toMat 1 2) ∧
    (inZBSmall ns.l13 = true ∧ zbToInt ns.l13 = s.L.toMat 1 3) ∧
    (inZBSmall ns.l23 = true ∧ zbToInt ns.l23 = s.L.toMat 2 3) := by
  unfold toNatSOS4 at h
  split at h
  · rename_i l01 l02 l03 l12 l13 l23 h01 h02 h03 h12 h13 h23
    split at h; · cases h
    rename_i hdiag
    injection h with hns; subst hns
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, nat_ble_iff] at hdiag
    rcases hdiag with ⟨⟨⟨⟨⟨⟨⟨hd0a, hd0b⟩, hd1a⟩, hd1b⟩, hd2a⟩, hd2b⟩, hd3a⟩, hd3b⟩
    have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3
    simp only [Mat4x4.toMat, Vec4.toFin, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hp3
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
      intToZB_eq_some h01, intToZB_eq_some h02, intToZB_eq_some h03,
      intToZB_eq_some h12, intToZB_eq_some h13, intToZB_eq_some h23⟩
    · exact ⟨hd0a, hd0b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd1a, hd1b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd2a, hd2b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd3a, hd3b, Int.natAbs_of_nonneg (by omega)⟩
  · cases h

private lemma toNatSOS3_eq_some {s : SOS3} {ns : NatSOS3}
    (hpos : ∀ k : Fin 3, 1 ≤ s.L.toMat k k) (h : toNatSOS3 s = some ns) :
    ns.S = s.S ∧ ns.a0 = s.al0 ∧ ns.a1 = s.al1 ∧ ns.a2 = s.al2 ∧
    (1 ≤ ns.l00 ∧ ns.l00 ≤ 2048 ∧ (ns.l00 : ℤ) = s.L.toMat 0 0) ∧
    (1 ≤ ns.l11 ∧ ns.l11 ≤ 2048 ∧ (ns.l11 : ℤ) = s.L.toMat 1 1) ∧
    (1 ≤ ns.l22 ∧ ns.l22 ≤ 2048 ∧ (ns.l22 : ℤ) = s.L.toMat 2 2) ∧
    (inZBSmall ns.l01 = true ∧ zbToInt ns.l01 = s.L.toMat 0 1) ∧
    (inZBSmall ns.l02 = true ∧ zbToInt ns.l02 = s.L.toMat 0 2) ∧
    (inZBSmall ns.l12 = true ∧ zbToInt ns.l12 = s.L.toMat 1 2) := by
  unfold toNatSOS3 at h
  split at h
  · rename_i l01 l02 l12 h01 h02 h12
    split at h; · cases h
    rename_i hdiag
    injection h with hns; subst hns
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, nat_ble_iff] at hdiag
    rcases hdiag with ⟨⟨⟨⟨⟨hd0a, hd0b⟩, hd1a⟩, hd1b⟩, hd2a⟩, hd2b⟩
    have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2
    simp only [Mat3x3.toMat, Vec3.toFin, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_,
      intToZB_eq_some h01, intToZB_eq_some h02, intToZB_eq_some h12⟩
    · exact ⟨hd0a, hd0b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd1a, hd1b, Int.natAbs_of_nonneg (by omega)⟩
    · exact ⟨hd2a, hd2b, Int.natAbs_of_nonneg (by omega)⟩
  · cases h

private lemma quad_congr_eval {d : ℕ} (M A : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ) :
    x ⬝ᵥ ((Mᵀ * (A * M)) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (A *ᵥ (M *ᵥ x)) := by
  have hmul : (Mᵀ * (A * M)) *ᵥ x = Mᵀ *ᵥ (A *ᵥ (M *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmul]
  set y := A *ᵥ (M *ᵥ x)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma no_fifth_point_mul_signedPermMat {u : Matrix (Fin 2) (Fin 6) ℤ}
    (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ j : Fin 6, ε j = 1 ∨ ε j = -1)
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)) :
    ¬ ∃ x ∈ subtorusFromGenerators (u * signedPermMat σ ε),
      ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
  rintro ⟨x', ⟨θ, z', hx'_eq⟩, hx'⟩
  apply hno_pt
  let x : Fin 6 → ℝ := fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ)
  refine ⟨x, ⟨θ, 0, fun j ↦ by simp [x]⟩, fun j ↦ ?_⟩
  let k : Fin 6 := σ.symm j
  have hσk : σ k = j := σ.apply_symm_apply j
  have hk_bound := hx' k
  rw [hx'_eq k] at hk_bound
  have hx'k : (∑ r : Fin 2, θ r * ((u * signedPermMat σ ε) r k : ℝ)) + (z' k : ℝ) =
      (ε k : ℝ) * x j + (z' k : ℝ) := by
    dsimp [x]
    simp only [mul_signedPermMat_apply, Int.cast_mul, hσk, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hx'k, distInt_add_int] at hk_bound
  rcases hε k with h1 | hm1
  · rw [h1, Int.cast_one, one_mul] at hk_bound; exact hk_bound
  · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul, distInt_neg] at hk_bound; exact hk_bound

private lemma bm5_toZMod5_of_col5Spec {B : Matrix (Fin 5) (Fin 6) ℤ} {adj : Matrix (Fin 5) (Fin 5) ℤ}
    {bm5 bmQ bzb vjMB : Mat5x6Cols} {wj : Fin 6 → Nat}
    (hcols : Col5Spec B adj bm5 bmQ bzb vjMB wj) :
    bm5.toZMod5 = intMatToZMod5 B := by
  ext r j
  have hj := (hcols j).1
  dsimp [Mat5x6Cols.toZMod5]
  rw [hj]
  fin_cases r <;> simpa [Col5Nat.toZMod5, intMatToZMod5] using intModNat_cast_zmod5 (B _ j)

private lemma bm5_toZMod5_of_col4Spec {B : Matrix (Fin 4) (Fin 6) ℤ} {adj : Matrix (Fin 4) (Fin 4) ℤ}
    {bm5 bmQ bzb vjMB : Mat4x6Cols} {wj : Fin 6 → Nat}
    (hcols : Col4Spec B adj bm5 bmQ bzb vjMB wj) :
    bm5.toZMod5 = intMatToZMod5 B := by
  ext r j
  have hj := (hcols j).1
  dsimp [Mat4x6Cols.toZMod5]
  rw [hj]
  fin_cases r <;> simpa [Col4Nat.toZMod5, intMatToZMod5] using intModNat_cast_zmod5 (B _ j)

private lemma bm5_toZMod5_of_col3Spec {B : Matrix (Fin 3) (Fin 6) ℤ} {adj : Matrix (Fin 3) (Fin 3) ℤ}
    {bm5 bzb vjMB : Mat3x6Cols}
    (hcols : Col3Spec B adj bm5 bzb vjMB) :
    bm5.toZMod5 = intMatToZMod5 B := by
  ext r j
  have hj := (hcols j).1
  dsimp [Mat3x6Cols.toZMod5]
  rw [hj]
  fin_cases r <;> simpa [Col3Nat.toZMod5, intMatToZMod5] using intModNat_cast_zmod5 (B _ j)

private lemma zb_mod5_lt_and_cast {cb : Nat} {v : ℤ} (h : zbToInt cb = v) :
    Nat.mod cb 5 < 5 ∧ ((Nat.mod cb 5 : ℕ) : ZMod 5) = (v : ZMod 5) :=
  ⟨Nat.mod_lt cb (by decide), by rw [zb_natMod_5_cast_zmod5 cb, h]⟩

private lemma biasAbs_eq_natAbs {cb : Nat} {v : ℤ} (h : zbToInt cb = v) :
    biasAbs cb = v.natAbs := by
  have h1 : ((biasAbs cb : ℕ) : ℤ) = ((v.natAbs : ℕ) : ℤ) := by
    rw [biasAbs_spec, h, Int.natCast_natAbs]
  exact_mod_cast h1

private lemma gcd5Opt_eq_one_of_primitive {c : Fin 5 → ℤ} (hc : IsPrimitiveIntVec c)
    {c0 c1 c2 c3 c4 g : Nat}
    (h0 : zbToInt c0 = c 0) (h1 : zbToInt c1 = c 1) (h2 : zbToInt c2 = c 2)
    (h3 : zbToInt c3 = c 3) (h4 : zbToInt c4 = c 4)
    (hg : gcd5Opt (biasAbs c0) (biasAbs c1) (biasAbs c2) (biasAbs c3) (biasAbs c4) = some g) :
    g = 1 := by
  rw [gcd5Opt_eq_some hg, biasAbs_eq_natAbs h0, biasAbs_eq_natAbs h1, biasAbs_eq_natAbs h2,
    biasAbs_eq_natAbs h3, biasAbs_eq_natAbs h4, gcd5_eq_finset_gcd c,
    finset_gcd_eq_one_of_isPrimitiveIntVec hc]

private lemma gcd4Opt_eq_one_of_primitive {c : Fin 4 → ℤ} (hc : IsPrimitiveIntVec c)
    {c0 c1 c2 c3 g : Nat}
    (h0 : zbToInt c0 = c 0) (h1 : zbToInt c1 = c 1)
    (h2 : zbToInt c2 = c 2) (h3 : zbToInt c3 = c 3)
    (hg : gcd4Opt (biasAbs c0) (biasAbs c1) (biasAbs c2) (biasAbs c3) = some g) :
    g = 1 := by
  rw [gcd4Opt_eq_some hg, biasAbs_eq_natAbs h0, biasAbs_eq_natAbs h1,
    biasAbs_eq_natAbs h2, biasAbs_eq_natAbs h3, gcd4_eq_finset_gcd c,
    finset_gcd_eq_one_of_isPrimitiveIntVec hc]

private lemma gcd3Opt_eq_one_of_primitive {c : Fin 3 → ℤ} (hc : IsPrimitiveIntVec c)
    {c0 c1 c2 g : Nat}
    (h0 : zbToInt c0 = c 0) (h1 : zbToInt c1 = c 1) (h2 : zbToInt c2 = c 2)
    (hg : gcd3Opt (biasAbs c0) (biasAbs c1) (biasAbs c2) = some g) :
    g = 1 := by
  rw [gcd3Opt_eq_some hg, biasAbs_eq_natAbs h0, biasAbs_eq_natAbs h1,
    biasAbs_eq_natAbs h2, gcd3_eq_finset_gcd c,
    finset_gcd_eq_one_of_isPrimitiveIntVec hc]

/-! ### Section 2: `BTree` Canonical Index Lookup, `MinTree` Matching, and Context Equality -/

private def BTree.depthLe {α : Type} : BTree α → Nat → Bool
  | .empty, _ => true
  | .leaf _, _ => true
  | .branch _ _, 0 => false
  | .branch l r, d + 1 => l.depthLe d && r.depthLe d

private lemma btree_getD_mod_pow {α : Type} :
    ∀ (t : BTree α) (d idx : Nat) (dflt : α),
      t.depthLe d = true → t.getD idx dflt = t.getD (idx % 2 ^ d) dflt
  | .empty, _, _, _, _ => rfl
  | .leaf _, _, _, _, _ => rfl
  | .branch _ _, 0, _, _, h => by simp [BTree.depthLe] at h
  | .branch l r, d + 1, idx, dflt, h => by
    simp only [BTree.depthLe, Bool.and_eq_true] at h
    simp only [BTree.getD, forceNat_eq, nat_div_eq, nat_mod_eq]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hmod2 : (idx % 2 ^ (d + 1)) % 2 = idx % 2 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdiv2 : (idx % 2 ^ (d + 1)) / 2 = (idx / 2) % 2 ^ d := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have hbeq : Nat.beq ((idx % 2 ^ (d + 1)) % 2) 0 = Nat.beq (idx % 2) 0 := by
      rw [hmod2]
    cases hb : Nat.beq (idx % 2) 0
    · have hb' : Nat.beq ((idx % 2 ^ (d + 1)) % 2) 0 = false := hbeq.trans hb
      simp only [hb', hdiv2, Bool.false_eq_true, ↓reduceIte]
      exact btree_getD_mod_pow r d (idx / 2) dflt h.2
    · have hb' : Nat.beq ((idx % 2 ^ (d + 1)) % 2) 0 = true := hbeq.trans hb
      simp only [hb', hdiv2, ↓reduceIte]
      exact btree_getD_mod_pow l d (idx / 2) dflt h.1

private def vec6ZBEq (a b : Vec6ZB) : Bool :=
  Nat.beq a.a0 b.a0 && Nat.beq a.a1 b.a1 && Nat.beq a.a2 b.a2 &&
  Nat.beq a.a3 b.a3 && Nat.beq a.a4 b.a4 && Nat.beq a.a5 b.a5

private lemma vec6ZBEq_eq_true {a b : Vec6ZB} (h : vec6ZBEq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩; rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only [vec6ZBEq, Bool.and_eq_true, nat_beq_iff] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private def nodeD2MinEq (a b : NodeD2Min) : Bool :=
  vec6ZBEq a.B.r0 b.B.r0 && vec6ZBEq a.B.r1 b.B.r1 &&
  vec6ZBEq a.B.r2 b.B.r2 && vec6ZBEq a.B.r3 b.B.r3 &&
  Nat.beq a.minMNum b.minMNum && Nat.beq a.minMDen b.minMDen && Nat.beq a.dG b.dG

private lemma nodeD2MinEq_eq_true {a b : NodeD2Min} (h : nodeD2MinEq a b = true) : a = b := by
  rcases a with ⟨⟨ar0, ar1, ar2, ar3⟩, amn, amd, adg⟩
  rcases b with ⟨⟨br0, br1, br2, br3⟩, bmn, bmd, bdg⟩
  simp only [nodeD2MinEq, Bool.and_eq_true, nat_beq_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩, rfl⟩, rfl⟩
  rw [vec6ZBEq_eq_true h0, vec6ZBEq_eq_true h1, vec6ZBEq_eq_true h2, vec6ZBEq_eq_true h3]

private lemma sixTorusD2MinTree_depth10 : sixTorusD2MinTree.depthLe 10 = true := by
  decide +kernel

private lemma sixTorusD2MinTree_wrap_ok :
    ((List.range 1024).drop 634).all (fun k =>
      nodeD2MinEq (sixTorusD2MinTree.getD k dfltD2Min)
        (sixTorusD2MinTree.getD (k - 512) dfltD2Min)) = true := by
  decide +kernel

private lemma sixTorusD2MinTree_canon_idx (tidx : Nat) :
    ∃ idx < 634,
      sixTorusD2MinTree.getD tidx dfltD2Min = sixTorusD2MinTree.getD idx dfltD2Min := by
  rw [btree_getD_mod_pow sixTorusD2MinTree 10 tidx dfltD2Min sixTorusD2MinTree_depth10]
  set k := tidx % 2 ^ 10
  have hk_lt : k < 1024 := Nat.mod_lt tidx (by decide)
  by_cases hk : k < 634
  · exact ⟨k, hk, rfl⟩
  · refine ⟨k - 512, by omega, ?_⟩
    have hmem : k ∈ (List.range 1024).drop 634 := by
      rw [List.mem_iff_getElem]
      refine ⟨k - 634, ?_, ?_⟩
      · simp; omega
      · simp; omega
    exact nodeD2MinEq_eq_true (List.all_eq_true.mp sixTorusD2MinTree_wrap_ok k hmem)

private lemma sixTorusD3MinTree_depth11 : sixTorusD3MinTree.depthLe 11 = true := by
  decide +kernel

private lemma sixTorusD3MinTree_canon_idx (tidx : Nat) :
    ∃ idx < 2046,
      sixTorusD3MinTree.getD tidx dfltD3Min = sixTorusD3MinTree.getD idx dfltD3Min := by
  rw [btree_getD_mod_pow sixTorusD3MinTree 11 tidx dfltD3Min sixTorusD3MinTree_depth11]
  set k := tidx % 2 ^ 11
  have hk_lt : k < 2048 := Nat.mod_lt tidx (by decide)
  by_cases hk : k < 2046
  · exact ⟨k, hk, rfl⟩
  · have hcases : k = 2046 ∨ k = 2047 := by omega
    rcases hcases with h2046 | h2047
    · rw [h2046]
      exact ⟨1022, by decide, rfl⟩
    · rw [h2047]
      exact ⟨1023, by decide, rfl⟩

private lemma sixTorusD1List_eq_map :
    sixTorusD1List = (List.range 24).map (fun idx => sixTorusD1Tree.getD idx dfltNodeD1) := by
  rfl

private lemma sixTorusD1List_mem_idx {nd : NodeD1} (hmem : nd ∈ sixTorusD1List) :
    ∃ idx < 24, sixTorusD1Tree.getD idx dfltNodeD1 = nd := by
  rw [sixTorusD1List_eq_map, List.mem_map] at hmem
  rcases hmem with ⟨idx, hidx, heq⟩
  exact ⟨idx, List.mem_range.mp hidx, heq⟩

private lemma checkD2MinTreeRange_at {d2Full : BTree NodeD2} {d2Min : BTree NodeD2Min}
    {dfltFull : NodeD2} :
    ∀ (cnt start idx : Nat),
      checkD2MinTreeRange d2Full d2Min dfltFull cnt start = true →
      start ≤ idx → idx < start + cnt →
      checkNodeD2MinMatch (d2Full.getD idx dfltFull) (d2Min.getD idx dfltD2Min) = true
  | 0, _, _, _, hlo, hhi => by omega
  | cnt + 1, start, idx, hok, hlo, hhi => by
    simp only [checkD2MinTreeRange, Bool.and_eq_true, nat_add_eq] at hok
    by_cases heq : idx = start
    · subst heq; exact hok.1
    · exact checkD2MinTreeRange_at cnt (start + 1) idx hok.2 (by omega) (by omega)

private lemma checkD3MinTreeRange_at {d3Full : BTree NodeD3} {d3Min : BTree NodeD3Min}
    {dfltFull : NodeD3} :
    ∀ (cnt start idx : Nat),
      checkD3MinTreeRange d3Full d3Min dfltFull cnt start = true →
      start ≤ idx → idx < start + cnt →
      checkNodeD3MinMatch (d3Full.getD idx dfltFull) (d3Min.getD idx dfltD3Min) = true
  | 0, _, _, _, hlo, hhi => by omega
  | cnt + 1, start, idx, hok, hlo, hhi => by
    simp only [checkD3MinTreeRange, Bool.and_eq_true, nat_add_eq] at hok
    by_cases heq : idx = start
    · subst heq; exact hok.1
    · exact checkD3MinTreeRange_at cnt (start + 1) idx hok.2 (by omega) (by omega)

private def Vec6ZB.Spec (vz : Vec6ZB) (v : Fin 6 → ℤ) : Prop :=
  (inZBSmall vz.a0 = true ∧ zbToInt vz.a0 = v 0) ∧
  (inZBSmall vz.a1 = true ∧ zbToInt vz.a1 = v 1) ∧
  (inZBSmall vz.a2 = true ∧ zbToInt vz.a2 = v 2) ∧
  (inZBSmall vz.a3 = true ∧ zbToInt vz.a3 = v 3) ∧
  (inZBSmall vz.a4 = true ∧ zbToInt vz.a4 = v 4) ∧
  (inZBSmall vz.a5 = true ∧ zbToInt vz.a5 = v 5)

private lemma checkNodeD2MinMatch_spec {nd : NodeD2} {m : NodeD2Min}
    (h : checkNodeD2MinMatch nd m = true) :
    nd.minMNum = m.minMNum ∧ nd.minMDen = m.minMDen ∧ nd.dG = m.dG ∧
    m.B.r0.Spec (fun j ↦ nd.B.toMat 0 j) ∧
    m.B.r1.Spec (fun j ↦ nd.B.toMat 1 j) ∧
    m.B.r2.Spec (fun j ↦ nd.B.toMat 2 j) ∧
    m.B.r3.Spec (fun j ↦ nd.B.toMat 3 j) := by
  unfold checkNodeD2MinMatch at h
  simp only [Bool.and_eq_true, nat_beq_iff] at h
  rcases h with ⟨⟨⟨hnum, hden⟩, hdG⟩, hrows⟩
  cases hr0 : vec6ToZB nd.B.r0 <;> rw [hr0] at hrows; · cases hrows
  cases hr1 : vec6ToZB nd.B.r1 <;> rw [hr1] at hrows; · cases hrows
  cases hr2 : vec6ToZB nd.B.r2 <;> rw [hr2] at hrows; · cases hrows
  cases hr3 : vec6ToZB nd.B.r3 <;> rw [hr3] at hrows; · cases hrows
  dsimp only at hrows
  simp only [Bool.and_eq_true] at hrows
  rcases hrows with ⟨⟨⟨he0, he1⟩, he2⟩, he3⟩
  have heq6 : ∀ (a b : Vec6ZB),
      ((((Nat.beq a.a0 b.a0 = true ∧ Nat.beq a.a1 b.a1 = true) ∧ Nat.beq a.a2 b.a2 = true) ∧
        Nat.beq a.a3 b.a3 = true) ∧ Nat.beq a.a4 b.a4 = true) ∧ Nat.beq a.a5 b.a5 = true →
      a = b := by
    intro ⟨a0,a1,a2,a3,a4,a5⟩ ⟨b0,b1,b2,b3,b4,b5⟩ hh
    simp only [nat_beq_iff] at hh
    rcases hh with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  rw [← heq6 _ _ he0, ← heq6 _ _ he1, ← heq6 _ _ he2, ← heq6 _ _ he3]
  exact ⟨hnum, hden, hdG,
    vec6ToZB_eq_some hr0, vec6ToZB_eq_some hr1, vec6ToZB_eq_some hr2, vec6ToZB_eq_some hr3⟩

private lemma checkNodeD3MinMatch_spec {nd : NodeD3} {m : NodeD3Min}
    (h : checkNodeD3MinMatch nd m = true) :
    nd.minMNum = m.minMNum ∧ nd.minMDen = m.minMDen ∧ nd.dG = m.dG ∧
    m.B.r0.Spec (fun j ↦ nd.B.toMat 0 j) ∧
    m.B.r1.Spec (fun j ↦ nd.B.toMat 1 j) ∧
    m.B.r2.Spec (fun j ↦ nd.B.toMat 2 j) := by
  unfold checkNodeD3MinMatch at h
  simp only [Bool.and_eq_true, nat_beq_iff] at h
  rcases h with ⟨⟨⟨hnum, hden⟩, hdG⟩, hrows⟩
  cases hr0 : vec6ToZB nd.B.r0 <;> rw [hr0] at hrows; · cases hrows
  cases hr1 : vec6ToZB nd.B.r1 <;> rw [hr1] at hrows; · cases hrows
  cases hr2 : vec6ToZB nd.B.r2 <;> rw [hr2] at hrows; · cases hrows
  dsimp only at hrows
  simp only [Bool.and_eq_true] at hrows
  rcases hrows with ⟨⟨he0, he1⟩, he2⟩
  have heq6 : ∀ (a b : Vec6ZB),
      ((((Nat.beq a.a0 b.a0 = true ∧ Nat.beq a.a1 b.a1 = true) ∧ Nat.beq a.a2 b.a2 = true) ∧
        Nat.beq a.a3 b.a3 = true) ∧ Nat.beq a.a4 b.a4 = true) ∧ Nat.beq a.a5 b.a5 = true →
      a = b := by
    intro ⟨a0,a1,a2,a3,a4,a5⟩ ⟨b0,b1,b2,b3,b4,b5⟩ hh
    simp only [nat_beq_iff] at hh
    rcases hh with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  rw [← heq6 _ _ he0, ← heq6 _ _ he1, ← heq6 _ _ he2]
  exact ⟨hnum, hden, hdG, vec6ToZB_eq_some hr0, vec6ToZB_eq_some hr1, vec6ToZB_eq_some hr2⟩

private lemma checkCtxD1Eq_eqFBs : ∀ (xs ys : List FastBall5),
    checkCtxD1Eq.eqFBs xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, hf => by simp [checkCtxD1Eq.eqFBs] at hf
  | _ :: _, [], hf => by simp [checkCtxD1Eq.eqFBs] at hf
  | ⟨a0,a1,a2,a3,a4,aA,aB,aC⟩ :: xs, ⟨b0,b1,b2,b3,b4,bA,bB,bC⟩ :: ys, hf => by
    simp only [checkCtxD1Eq.eqFBs, Bool.and_eq_true, nat_beq_iff] at hf
    rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hrest⟩
    rw [checkCtxD1Eq_eqFBs xs ys hrest]

private lemma checkCtxD1Eq_eq {a b : CtxD1} (h : checkCtxD1Eq a b = true) : a = b := by
  have heqC5 : ∀ (u v : Col5Nat),
      (((Nat.beq u.r0 v.r0 = true ∧ Nat.beq u.r1 v.r1 = true) ∧ Nat.beq u.r2 v.r2 = true) ∧
       Nat.beq u.r3 v.r3 = true) ∧ Nat.beq u.r4 v.r4 = true → u = v := by
    intro ⟨u0, u1, u2, u3, u4⟩ ⟨v0, v1, v2, v3, v4⟩ hc
    simp only [nat_beq_iff] at hc
    rcases hc with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  rcases a with ⟨adG, aminQ, amaxQ, arem0,
    ⟨ab50,ab51,ab52,ab53,ab54,ab55⟩, ⟨abQ0,abQ1,abQ2,abQ3,abQ4,abQ5⟩,
    ⟨abz0,abz1,abz2,abz3,abz4,abz5⟩, ⟨av0,av1,av2,av3,av4,av5⟩,
    aw0, aw1, aw2, aw3, aw4, aw5,
    ⟨aS,aa0,aa1,aa2,aa3,aa4,al00,al01,al02,al03,al04,al11,al12,al13,al14,al22,al23,al24,al33,al34,al44⟩,
    afbs⟩
  rcases b with ⟨bdG, bminQ, bmaxQ, brem0,
    ⟨bb50,bb51,bb52,bb53,bb54,bb55⟩, ⟨bbQ0,bbQ1,bbQ2,bbQ3,bbQ4,bbQ5⟩,
    ⟨bbz0,bbz1,bbz2,bbz3,bbz4,bbz5⟩, ⟨bv0,bv1,bv2,bv3,bv4,bv5⟩,
    bw0, bw1, bw2, bw3, bw4, bw5,
    ⟨bS,ba0,ba1,ba2,ba3,ba4,bl00,bl01,bl02,bl03,bl04,bl11,bl12,bl13,bl14,bl22,bl23,bl24,bl33,bl34,bl44⟩,
    bfbs⟩
  unfold checkCtxD1Eq at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hm5⟩, hmQ⟩, hmz⟩, hmv⟩,
    hw0⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hns⟩, hfbs⟩
  simp only [nat_beq_iff] at h1 h2 h3 h4 hw0 hw1 hw2 hw3 hw4 hw5 hns
  subst h1 h2 h3 h4 hw0 hw1 hw2 hw3 hw4 hw5
  rcases hns with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases hm5 with ⟨⟨⟨⟨⟨e50, e51⟩, e52⟩, e53⟩, e54⟩, e55⟩
  rcases hmQ with ⟨⟨⟨⟨⟨eQ0, eQ1⟩, eQ2⟩, eQ3⟩, eQ4⟩, eQ5⟩
  rcases hmz with ⟨⟨⟨⟨⟨ez0, ez1⟩, ez2⟩, ez3⟩, ez4⟩, ez5⟩
  rcases hmv with ⟨⟨⟨⟨⟨ev0, ev1⟩, ev2⟩, ev3⟩, ev4⟩, ev5⟩
  rw [heqC5 _ _ e50, heqC5 _ _ e51, heqC5 _ _ e52, heqC5 _ _ e53, heqC5 _ _ e54, heqC5 _ _ e55,
      heqC5 _ _ eQ0, heqC5 _ _ eQ1, heqC5 _ _ eQ2, heqC5 _ _ eQ3, heqC5 _ _ eQ4, heqC5 _ _ eQ5,
      heqC5 _ _ ez0, heqC5 _ _ ez1, heqC5 _ _ ez2, heqC5 _ _ ez3, heqC5 _ _ ez4, heqC5 _ _ ez5,
      heqC5 _ _ ev0, heqC5 _ _ ev1, heqC5 _ _ ev2, heqC5 _ _ ev3, heqC5 _ _ ev4, heqC5 _ _ ev5,
      checkCtxD1Eq_eqFBs afbs bfbs hfbs]

private lemma checkCtxD2Eq_eqBs : ∀ (xs ys : List Ball4),
    checkCtxD2Eq.eqBs xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, hf => by simp [checkCtxD2Eq.eqBs] at hf
  | _ :: _, [], hf => by simp [checkCtxD2Eq.eqBs] at hf
  | ⟨a0,a1,a2,a3,arn,ard⟩ :: xs, ⟨b0,b1,b2,b3,brn,brd⟩ :: ys, hf => by
    simp only [checkCtxD2Eq.eqBs, Bool.and_eq_true, nat_beq_iff] at hf
    rcases hf with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hrest⟩
    rw [checkCtxD2Eq_eqBs xs ys hrest]

private lemma checkCtxD2Eq_eq {a b : CtxD2} (h : checkCtxD2Eq a b = true) : a = b := by
  have heqC4 : ∀ (u v : Col4Nat),
      ((Nat.beq u.r0 v.r0 = true ∧ Nat.beq u.r1 v.r1 = true) ∧ Nat.beq u.r2 v.r2 = true) ∧
      Nat.beq u.r3 v.r3 = true → u = v := by
    intro ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ hc
    simp only [nat_beq_iff] at hc
    rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  rcases a with ⟨adG, aminQ, amaxQ,
    ⟨ab50,ab51,ab52,ab53,ab54,ab55⟩, ⟨abQ0,abQ1,abQ2,abQ3,abQ4,abQ5⟩,
    ⟨abz0,abz1,abz2,abz3,abz4,abz5⟩, ⟨av0,av1,av2,av3,av4,av5⟩,
    aw0, aw1, aw2, aw3, aw4, aw5, aballs⟩
  rcases b with ⟨bdG, bminQ, bmaxQ,
    ⟨bb50,bb51,bb52,bb53,bb54,bb55⟩, ⟨bbQ0,bbQ1,bbQ2,bbQ3,bbQ4,bbQ5⟩,
    ⟨bbz0,bbz1,bbz2,bbz3,bbz4,bbz5⟩, ⟨bv0,bv1,bv2,bv3,bv4,bv5⟩,
    bw0, bw1, bw2, bw3, bw4, bw5, bballs⟩
  unfold checkCtxD2Eq at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hm5⟩, hmQ⟩, hmz⟩, hmv⟩,
    hw0⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hbs⟩
  simp only [nat_beq_iff] at h1 h2 h3 hw0 hw1 hw2 hw3 hw4 hw5
  subst h1 h2 h3 hw0 hw1 hw2 hw3 hw4 hw5
  rcases hm5 with ⟨⟨⟨⟨⟨e50, e51⟩, e52⟩, e53⟩, e54⟩, e55⟩
  rcases hmQ with ⟨⟨⟨⟨⟨eQ0, eQ1⟩, eQ2⟩, eQ3⟩, eQ4⟩, eQ5⟩
  rcases hmz with ⟨⟨⟨⟨⟨ez0, ez1⟩, ez2⟩, ez3⟩, ez4⟩, ez5⟩
  rcases hmv with ⟨⟨⟨⟨⟨ev0, ev1⟩, ev2⟩, ev3⟩, ev4⟩, ev5⟩
  rw [heqC4 _ _ e50, heqC4 _ _ e51, heqC4 _ _ e52, heqC4 _ _ e53, heqC4 _ _ e54, heqC4 _ _ e55,
      heqC4 _ _ eQ0, heqC4 _ _ eQ1, heqC4 _ _ eQ2, heqC4 _ _ eQ3, heqC4 _ _ eQ4, heqC4 _ _ eQ5,
      heqC4 _ _ ez0, heqC4 _ _ ez1, heqC4 _ _ ez2, heqC4 _ _ ez3, heqC4 _ _ ez4, heqC4 _ _ ez5,
      heqC4 _ _ ev0, heqC4 _ _ ev1, heqC4 _ _ ev2, heqC4 _ _ ev3, heqC4 _ _ ev4, heqC4 _ _ ev5,
      checkCtxD2Eq_eqBs aballs bballs hbs]


/-! ### Section 3: Shared Arithmetic/KZ Helpers, `checkRowU{3,4,5}`, and `checkActiveEdge34` -/

@[simp] private lemma forceCol5_eq {α : Type} (c : Col5Nat) (k : Col5Nat → α) :
    forceCol5 c k = k c := by rcases c; rfl
@[simp] private lemma forceCol4_eq {α : Type} (c : Col4Nat) (k : Col4Nat → α) :
    forceCol4 c k = k c := by rcases c; rfl
@[simp] private lemma forceCol3_eq {α : Type} (c : Col3Nat) (k : Col3Nat → α) :
    forceCol3 c k = k c := by rcases c; rfl

private lemma div_ceil_le_of_mul_le {num den q : Nat} (hden : 1 ≤ den) (h : num ≤ den * q) :
    (num + (den - 1)) / den ≤ q := by
  have h1 : num + (den - 1) < den * q + den := by omega
  have h2 : den * q + den = den * (q + 1) := by ring
  have hdiv : (num + (den - 1)) / den < q + 1 := Nat.div_lt_of_lt_mul (h2 ▸ h1)
  omega

private lemma mul_le_of_div_pred_lt {num den q : Nat} (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hq : (num - 1) / den < q) :
    num ≤ q * den := by
  have hk : (num - 1) / den + 1 ≤ q := by omega
  have hdm := Nat.div_add_mod (num - 1) den
  have hmod : (num - 1) % den < den := Nat.mod_lt (num - 1) hden
  have h1 : num - 1 < den * ((num - 1) / den) + den := by omega
  have h2 : den * ((num - 1) / den) + den = ((num - 1) / den + 1) * den := by ring
  have hmul : ((num - 1) / den + 1) * den ≤ q * den := Nat.mul_le_mul_right den hk
  omega

private lemma abs_le_of_mul_sq_le_isqrt {a rem rad : Nat} {L : ℤ}
    (ha : 1 ≤ a) (hterm : a * (L.natAbs * L.natAbs) ≤ rem)
    (hsqrt : isqrtChecked (Nat.div rem a) = some rad) :
    |L| ≤ (rad : ℤ) := by
  rw [nat_div_eq] at hsqrt
  have hdiv : L.natAbs * L.natAbs ≤ rem / a :=
    (Nat.le_div_iff_mul_le ha).mpr (by nlinarith)
  have hlt : L.natAbs * L.natAbs < (rad + 1) * (rad + 1) :=
    lt_of_le_of_lt hdiv (isqrtChecked_eq_some hsqrt).2
  have hnat : L.natAbs ≤ rad := by
    by_contra hgt; nlinarith
  have hZ : (L.natAbs : ℤ) ≤ (rad : ℤ) := by exact_mod_cast hnat
  rwa [Int.natCast_natAbs] at hZ

private lemma outer_coord_in_range {lii rad : Nat} {v : ℤ}
    (hlii : 1 ≤ lii) (hv_nn : 0 ≤ v) (habs : |(lii : ℤ) * v| ≤ (rad : ℤ)) :
    ∃ cb : Nat, zbToInt cb = v ∧ ZB ≤ cb ∧ cb < ZB + (rad / lii + 1) := by
  have hprod : lii * v.natAbs ≤ rad := by
    have hvZ : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv_nn
    have h1 : (lii : ℤ) * (v.natAbs : ℤ) ≤ (rad : ℤ) := by
      rw [hvZ]; exact le_trans (le_abs_self _) habs
    exact_mod_cast h1
  have hdiv : v.natAbs ≤ rad / lii :=
    (Nat.le_div_iff_mul_le hlii).mpr (by nlinarith)
  refine ⟨ZB + v.natAbs, ?_, by omega, by omega⟩
  unfold zbToInt
  rw [Nat.cast_add, Int.natAbs_of_nonneg hv_nn]
  ring

private lemma project_left_mul_eq {m : ℕ}
    {A : Matrix (Fin 2) (Fin (m + 1)) ℤ} {c : Fin (m + 1) → ℤ} (hAc : A *ᵥ c = 0)
    {U' : Matrix (Fin m) (Fin (m + 1)) ℤ} {V' : Matrix (Fin (m + 1)) (Fin m) ℤ}
    {s₀ : Fin (m + 1) → ℤ}
    (hV'U' : V' * U' + Matrix.of (fun i j ↦ c i * s₀ j) = 1) :
    (A * V') * U' = A := by
  have hVU : V' * U' = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
      Matrix.of (fun i j ↦ c i * s₀ j) := eq_sub_of_add_eq hV'U'
  have hAcs : A * Matrix.of (fun i j ↦ c i * s₀ j) = 0 := by
    ext r j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    calc
      ∑ i : Fin (m + 1), A r i * (c i * s₀ j)
        = (∑ i : Fin (m + 1), A r i * c i) * s₀ j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (A *ᵥ c) r * s₀ j := rfl
      _ = 0 := by rw [hAc]; simp
  calc
    (A * V') * U' = A * (V' * U') := Matrix.mul_assoc _ _ _
    _ = A * ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
          Matrix.of (fun i j ↦ c i * s₀ j)) := by rw [hVU]
    _ = A := by rw [Matrix.mul_sub, Matrix.mul_one, hAcs, sub_zero]

private lemma kz_child_minM_bound {dG qEdge tMinMNum tMinMDen : Nat} {qChild : ℤ}
    (hdG : 1 ≤ dG) (hineq_edge : tMinMNum * dG ≤ qEdge * tMinMDen)
    (hkz : 3 * (qEdge : ℤ) * (qEdge : ℤ) ≤ 4 * (dG : ℤ) * qChild) :
    (3 * qEdge * tMinMNum : ℤ) ≤ (4 * tMinMDen : ℤ) * qChild := by
  have hdGZ : (0 : ℤ) < (dG : ℤ) := by exact_mod_cast hdG
  have hedgeZ : (tMinMNum : ℤ) * (dG : ℤ) ≤ (qEdge : ℤ) * (tMinMDen : ℤ) := by
    exact_mod_cast hineq_edge
  have hmul : (dG : ℤ) * (3 * (qEdge : ℤ) * (tMinMNum : ℤ)) ≤
      (dG : ℤ) * ((4 * (tMinMDen : ℤ)) * qChild) := by
    calc
      (dG : ℤ) * (3 * (qEdge : ℤ) * (tMinMNum : ℤ))
        = 3 * (qEdge : ℤ) * ((tMinMNum : ℤ) * (dG : ℤ)) := by ring
      _ ≤ 3 * (qEdge : ℤ) * ((qEdge : ℤ) * (tMinMDen : ℤ)) :=
          mul_le_mul_of_nonneg_left hedgeZ (by positivity)
      _ = (tMinMDen : ℤ) * (3 * (qEdge : ℤ) * (qEdge : ℤ)) := by ring
      _ ≤ (tMinMDen : ℤ) * (4 * (dG : ℤ) * qChild) :=
          mul_le_mul_of_nonneg_left hkz (Nat.cast_nonneg tMinMDen)
      _ = (dG : ℤ) * ((4 * (tMinMDen : ℤ)) * qChild) := by ring
  have h1 := le_of_mul_le_mul_left hmul hdGZ
  exact_mod_cast h1

private def eSign (eBit : Nat) : ℤ := if Nat.beq eBit 1 then 1 else -1

private lemma eSign_one_or_neg_one (eBit : Nat) : eSign eBit = 1 ∨ eSign eBit = -1 := by
  unfold eSign
  cases Nat.beq eBit 1
  · exact Or.inr rfl
  · exact Or.inl rfl

private def Col3ZBSpec (p : Col3Nat) (v : Fin 3 → ℤ) : Prop :=
  (inZBSmall p.r0 = true ∧ zbToInt p.r0 = v 0) ∧
  (inZBSmall p.r1 = true ∧ zbToInt p.r1 = v 1) ∧
  (inZBSmall p.r2 = true ∧ zbToInt p.r2 = v 2)

private def Col4ZBSpec (p : Col4Nat) (v : Fin 4 → ℤ) : Prop :=
  (inZBSmall p.r0 = true ∧ zbToInt p.r0 = v 0) ∧
  (inZBSmall p.r1 = true ∧ zbToInt p.r1 = v 1) ∧
  (inZBSmall p.r2 = true ∧ zbToInt p.r2 = v 2) ∧
  (inZBSmall p.r3 = true ∧ zbToInt p.r3 = v 3)

private def Col5ZBSpec (p : Col5Nat) (v : Fin 5 → ℤ) : Prop :=
  (inZBSmall p.r0 = true ∧ zbToInt p.r0 = v 0) ∧
  (inZBSmall p.r1 = true ∧ zbToInt p.r1 = v 1) ∧
  (inZBSmall p.r2 = true ∧ zbToInt p.r2 = v 2) ∧
  (inZBSmall p.r3 = true ∧ zbToInt p.r3 = v 3) ∧
  (inZBSmall p.r4 = true ∧ zbToInt p.r4 = v 4)

private lemma negCol3ZB_spec (eBit : Nat) {cz : Col3Nat} {v : Fin 3 → ℤ}
    (h : Col3ZBSpec cz v) :
    Col3ZBSpec (negCol3ZB eBit cz) (fun i ↦ v i * eSign eBit) := by
  rcases cz with ⟨r0, r1, r2⟩
  rcases h with ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  unfold negCol3ZB eSign
  cases hb : Nat.beq eBit 1
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Col3ZBSpec]
    exact ⟨by rw [← h0.2]; exact inZBSmall_sub_ZB2 h0.1,
           by rw [← h1.2]; exact inZBSmall_sub_ZB2 h1.1,
           by rw [← h2.2]; exact inZBSmall_sub_ZB2 h2.1⟩
  · simp only [↓reduceIte, mul_one, Col3ZBSpec]
    exact ⟨h0, h1, h2⟩

private lemma negCol4ZB_spec (eBit : Nat) {cz : Col4Nat} {v : Fin 4 → ℤ}
    (h : Col4ZBSpec cz v) :
    Col4ZBSpec (negCol4ZB eBit cz) (fun i ↦ v i * eSign eBit) := by
  rcases cz with ⟨r0, r1, r2, r3⟩
  rcases h with ⟨h0, h1, h2, h3⟩
  dsimp only at h0 h1 h2 h3
  unfold negCol4ZB eSign
  cases hb : Nat.beq eBit 1
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Col4ZBSpec]
    exact ⟨by rw [← h0.2]; exact inZBSmall_sub_ZB2 h0.1,
           by rw [← h1.2]; exact inZBSmall_sub_ZB2 h1.1,
           by rw [← h2.2]; exact inZBSmall_sub_ZB2 h2.1,
           by rw [← h3.2]; exact inZBSmall_sub_ZB2 h3.1⟩
  · simp only [↓reduceIte, mul_one, Col4ZBSpec]
    exact ⟨h0, h1, h2, h3⟩

private lemma negCol5ZB_spec (eBit : Nat) {cz : Col5Nat} {v : Fin 5 → ℤ}
    (h : Col5ZBSpec cz v) :
    Col5ZBSpec (negCol5ZB eBit cz) (fun i ↦ v i * eSign eBit) := by
  rcases cz with ⟨r0, r1, r2, r3, r4⟩
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4
  unfold negCol5ZB eSign
  cases hb : Nat.beq eBit 1
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Col5ZBSpec]
    exact ⟨by rw [← h0.2]; exact inZBSmall_sub_ZB2 h0.1,
           by rw [← h1.2]; exact inZBSmall_sub_ZB2 h1.1,
           by rw [← h2.2]; exact inZBSmall_sub_ZB2 h2.1,
           by rw [← h3.2]; exact inZBSmall_sub_ZB2 h3.1,
           by rw [← h4.2]; exact inZBSmall_sub_ZB2 h4.1⟩
  · simp only [↓reduceIte, mul_one, Col5ZBSpec]
    exact ⟨h0, h1, h2, h3, h4⟩

private lemma checkRowU3_sound {base dG c0 c1 c2 : Nat}
    {p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 : Col3Nat} {tr : Vec6ZB}
    {c : Fin 3 → ℤ} {BP : Matrix (Fin 3) (Fin 6) ℤ} {tRow : Fin 6 → ℤ}
    (hc0 : inZBSmall c0 = true ∧ zbToInt c0 = c 0)
    (hc1 : inZBSmall c1 = true ∧ zbToInt c1 = c 1)
    (hc2 : inZBSmall c2 = true ∧ zbToInt c2 = c 2)
    (hp0 : Col3ZBSpec p0 (fun i ↦ BP i 0))
    (hp1 : Col3ZBSpec p1 (fun i ↦ BP i 1))
    (hp2 : Col3ZBSpec p2 (fun i ↦ BP i 2))
    (hp3 : Col3ZBSpec p3 (fun i ↦ BP i 3))
    (hp4 : Col3ZBSpec p4 (fun i ↦ BP i 4))
    (hp5 : Col3ZBSpec p5 (fun i ↦ BP i 5))
    (htr : tr.Spec tRow)
    (hok : checkRowU3 base dG c0 c1 c2 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr = true) :
    ∃ uRow : Fin 3 → ℤ,
      uRow ⬝ᵥ c = 0 ∧ ∀ k : Fin 6, (∑ i : Fin 3, uRow i * BP i k) = tRow k := by
  rcases tr with ⟨t0, t1, t2, t3, t4, t5⟩
  rcases p0 with ⟨p00,p01,p02⟩; rcases p1 with ⟨p10,p11,p12⟩; rcases p2 with ⟨p20,p21,p22⟩
  rcases p3 with ⟨p30,p31,p32⟩; rcases p4 with ⟨p40,p41,p42⟩; rcases p5 with ⟨p50,p51,p52⟩
  rcases m0 with ⟨m00,m01,m02⟩; rcases m1 with ⟨m10,m11,m12⟩; rcases m2 with ⟨m20,m21,m22⟩
  rcases m3 with ⟨m30,m31,m32⟩; rcases m4 with ⟨m40,m41,m42⟩; rcases m5 with ⟨m50,m51,m52⟩
  unfold checkRowU3 at hok
  dsimp only at hok
  rcases forceNat_elim hok with ⟨u0, _, hok⟩
  rcases forceNat_elim hok with ⟨u1, _, hok⟩
  rcases forceNat_elim hok with ⟨u2, _, hok⟩
  simp only [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0, hu1⟩, hu2⟩, hdotc⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩
  let uRow : Fin 3 → ℤ := ![zbToInt u0, zbToInt u1, zbToInt u2]
  have hau0 := inZBSmall_spec hu0; have hau1 := inZBSmall_spec hu1; have hau2 := inZBSmall_spec hu2
  have hcol : ∀ {q0 q1 q2 tk : Nat} {v : Fin 3 → ℤ} {tv : ℤ},
      Col3ZBSpec ⟨q0, q1, q2⟩ v → zbToInt tk = tv →
      biasDot3 u0 u1 u2 q0 q1 q2 = tk →
      (∑ i : Fin 3, uRow i * v i) = tv := by
    intro q0 q1 q2 tk v tv ⟨hq0, hq1, hq2⟩ htk heq
    have hz := congrArg zbToInt heq
    rw [biasDot3_spec hau0 hau1 hau2 (inZBSmall_spec hq0.1) (inZBSmall_spec hq1.1)
      (inZBSmall_spec hq2.1), hq0.2, hq1.2, hq2.2, htk] at hz
    simpa [uRow, Fin.sum_univ_three] using hz
  refine ⟨uRow, ?_, fun k ↦ ?_⟩
  · have hz := congrArg zbToInt hdotc
    rw [biasDot3_spec hau0 hau1 hau2 (inZBSmall_spec hc0.1) (inZBSmall_spec hc1.1)
      (inZBSmall_spec hc2.1), hc0.2, hc1.2, hc2.2, zbToInt_ZB] at hz
    simpa [uRow, dotProduct, Fin.sum_univ_three] using hz
  · fin_cases k
    · exact hcol hp0 htr.1.2 hd0
    · exact hcol hp1 htr.2.1.2 hd1
    · exact hcol hp2 htr.2.2.1.2 hd2
    · exact hcol hp3 htr.2.2.2.1.2 hd3
    · exact hcol hp4 htr.2.2.2.2.1.2 hd4
    · exact hcol hp5 htr.2.2.2.2.2.2 hd5

private lemma checkRowU4_sound {base dG c0 c1 c2 c3 : Nat}
    {p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 : Col4Nat} {tr : Vec6ZB}
    {c : Fin 4 → ℤ} {BP : Matrix (Fin 4) (Fin 6) ℤ} {tRow : Fin 6 → ℤ}
    (hc0 : inZBSmall c0 = true ∧ zbToInt c0 = c 0)
    (hc1 : inZBSmall c1 = true ∧ zbToInt c1 = c 1)
    (hc2 : inZBSmall c2 = true ∧ zbToInt c2 = c 2)
    (hc3 : inZBSmall c3 = true ∧ zbToInt c3 = c 3)
    (hp0 : Col4ZBSpec p0 (fun i ↦ BP i 0))
    (hp1 : Col4ZBSpec p1 (fun i ↦ BP i 1))
    (hp2 : Col4ZBSpec p2 (fun i ↦ BP i 2))
    (hp3 : Col4ZBSpec p3 (fun i ↦ BP i 3))
    (hp4 : Col4ZBSpec p4 (fun i ↦ BP i 4))
    (hp5 : Col4ZBSpec p5 (fun i ↦ BP i 5))
    (htr : tr.Spec tRow)
    (hok : checkRowU4 base dG c0 c1 c2 c3 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr = true) :
    ∃ uRow : Fin 4 → ℤ,
      uRow ⬝ᵥ c = 0 ∧ ∀ k : Fin 6, (∑ i : Fin 4, uRow i * BP i k) = tRow k := by
  rcases tr with ⟨t0, t1, t2, t3, t4, t5⟩
  rcases p0 with ⟨p00,p01,p02,p03⟩; rcases p1 with ⟨p10,p11,p12,p13⟩; rcases p2 with ⟨p20,p21,p22,p23⟩
  rcases p3 with ⟨p30,p31,p32,p33⟩; rcases p4 with ⟨p40,p41,p42,p43⟩; rcases p5 with ⟨p50,p51,p52,p53⟩
  rcases m0 with ⟨m00,m01,m02,m03⟩; rcases m1 with ⟨m10,m11,m12,m13⟩; rcases m2 with ⟨m20,m21,m22,m23⟩
  rcases m3 with ⟨m30,m31,m32,m33⟩; rcases m4 with ⟨m40,m41,m42,m43⟩; rcases m5 with ⟨m50,m51,m52,m53⟩
  unfold checkRowU4 at hok
  dsimp only at hok
  rcases forceNat_elim hok with ⟨u0, _, hok⟩
  rcases forceNat_elim hok with ⟨u1, _, hok⟩
  rcases forceNat_elim hok with ⟨u2, _, hok⟩
  rcases forceNat_elim hok with ⟨u3, _, hok⟩
  simp only [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0, hu1⟩, hu2⟩, hu3⟩, hdotc⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩
  let uRow : Fin 4 → ℤ := ![zbToInt u0, zbToInt u1, zbToInt u2, zbToInt u3]
  have hau0 := inZBSmall_spec hu0; have hau1 := inZBSmall_spec hu1
  have hau2 := inZBSmall_spec hu2; have hau3 := inZBSmall_spec hu3
  have hcol : ∀ {q0 q1 q2 q3 tk : Nat} {v : Fin 4 → ℤ} {tv : ℤ},
      Col4ZBSpec ⟨q0, q1, q2, q3⟩ v → zbToInt tk = tv →
      biasDot4 u0 u1 u2 u3 q0 q1 q2 q3 = tk →
      (∑ i : Fin 4, uRow i * v i) = tv := by
    intro q0 q1 q2 q3 tk v tv ⟨hq0, hq1, hq2, hq3⟩ htk heq
    have hz := congrArg zbToInt heq
    rw [biasDot4_spec hau0 hau1 hau2 hau3
      (inZBSmall_spec hq0.1) (inZBSmall_spec hq1.1) (inZBSmall_spec hq2.1) (inZBSmall_spec hq3.1),
      hq0.2, hq1.2, hq2.2, hq3.2, htk] at hz
    simpa [uRow, Fin.sum_univ_four] using hz
  refine ⟨uRow, ?_, fun k ↦ ?_⟩
  · have hz := congrArg zbToInt hdotc
    rw [biasDot4_spec hau0 hau1 hau2 hau3
      (inZBSmall_spec hc0.1) (inZBSmall_spec hc1.1) (inZBSmall_spec hc2.1) (inZBSmall_spec hc3.1),
      hc0.2, hc1.2, hc2.2, hc3.2, zbToInt_ZB] at hz
    simpa [uRow, dotProduct, Fin.sum_univ_four] using hz
  · fin_cases k
    · exact hcol hp0 htr.1.2 hd0
    · exact hcol hp1 htr.2.1.2 hd1
    · exact hcol hp2 htr.2.2.1.2 hd2
    · exact hcol hp3 htr.2.2.2.1.2 hd3
    · exact hcol hp4 htr.2.2.2.2.1.2 hd4
    · exact hcol hp5 htr.2.2.2.2.2.2 hd5

private lemma checkRowU5_sound {base dG c0 c1 c2 c3 c4 : Nat}
    {p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 : Col5Nat} {tr : Vec6ZB}
    {c : Fin 5 → ℤ} {BP : Matrix (Fin 5) (Fin 6) ℤ} {tRow : Fin 6 → ℤ}
    (hc0 : inZBSmall c0 = true ∧ zbToInt c0 = c 0)
    (hc1 : inZBSmall c1 = true ∧ zbToInt c1 = c 1)
    (hc2 : inZBSmall c2 = true ∧ zbToInt c2 = c 2)
    (hc3 : inZBSmall c3 = true ∧ zbToInt c3 = c 3)
    (hc4 : inZBSmall c4 = true ∧ zbToInt c4 = c 4)
    (hp0 : Col5ZBSpec p0 (fun i ↦ BP i 0))
    (hp1 : Col5ZBSpec p1 (fun i ↦ BP i 1))
    (hp2 : Col5ZBSpec p2 (fun i ↦ BP i 2))
    (hp3 : Col5ZBSpec p3 (fun i ↦ BP i 3))
    (hp4 : Col5ZBSpec p4 (fun i ↦ BP i 4))
    (hp5 : Col5ZBSpec p5 (fun i ↦ BP i 5))
    (htr : tr.Spec tRow)
    (hok : checkRowU5 base dG c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr = true) :
    ∃ uRow : Fin 5 → ℤ,
      uRow ⬝ᵥ c = 0 ∧ ∀ k : Fin 6, (∑ i : Fin 5, uRow i * BP i k) = tRow k := by
  rcases tr with ⟨t0, t1, t2, t3, t4, t5⟩
  rcases p0 with ⟨p00,p01,p02,p03,p04⟩; rcases p1 with ⟨p10,p11,p12,p13,p14⟩
  rcases p2 with ⟨p20,p21,p22,p23,p24⟩; rcases p3 with ⟨p30,p31,p32,p33,p34⟩
  rcases p4 with ⟨p40,p41,p42,p43,p44⟩; rcases p5 with ⟨p50,p51,p52,p53,p54⟩
  rcases m0 with ⟨m00,m01,m02,m03,m04⟩; rcases m1 with ⟨m10,m11,m12,m13,m14⟩
  rcases m2 with ⟨m20,m21,m22,m23,m24⟩; rcases m3 with ⟨m30,m31,m32,m33,m34⟩
  rcases m4 with ⟨m40,m41,m42,m43,m44⟩; rcases m5 with ⟨m50,m51,m52,m53,m54⟩
  unfold checkRowU5 at hok
  dsimp only at hok
  rcases forceNat_elim hok with ⟨u0, _, hok⟩
  rcases forceNat_elim hok with ⟨u1, _, hok⟩
  rcases forceNat_elim hok with ⟨u2, _, hok⟩
  rcases forceNat_elim hok with ⟨u3, _, hok⟩
  rcases forceNat_elim hok with ⟨u4, _, hok⟩
  simp only [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0, hu1⟩, hu2⟩, hu3⟩, hu4⟩, hdotc⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩
  let uRow : Fin 5 → ℤ := ![zbToInt u0, zbToInt u1, zbToInt u2, zbToInt u3, zbToInt u4]
  have hau0 := inZBSmall_spec hu0; have hau1 := inZBSmall_spec hu1
  have hau2 := inZBSmall_spec hu2; have hau3 := inZBSmall_spec hu3; have hau4 := inZBSmall_spec hu4
  have hcol : ∀ {q0 q1 q2 q3 q4 tk : Nat} {v : Fin 5 → ℤ} {tv : ℤ},
      Col5ZBSpec ⟨q0, q1, q2, q3, q4⟩ v → zbToInt tk = tv →
      biasDot5 u0 u1 u2 u3 u4 q0 q1 q2 q3 q4 = tk →
      (∑ i : Fin 5, uRow i * v i) = tv := by
    intro q0 q1 q2 q3 q4 tk v tv ⟨hq0, hq1, hq2, hq3, hq4⟩ htk heq
    have hz := congrArg zbToInt heq
    rw [biasDot5_spec hau0 hau1 hau2 hau3 hau4
      (inZBSmall_spec hq0.1) (inZBSmall_spec hq1.1) (inZBSmall_spec hq2.1)
      (inZBSmall_spec hq3.1) (inZBSmall_spec hq4.1),
      hq0.2, hq1.2, hq2.2, hq3.2, hq4.2, htk] at hz
    simpa [uRow, Fin.sum_univ_five] using hz
  refine ⟨uRow, ?_, fun k ↦ ?_⟩
  · have hz := congrArg zbToInt hdotc
    rw [biasDot5_spec hau0 hau1 hau2 hau3 hau4
      (inZBSmall_spec hc0.1) (inZBSmall_spec hc1.1) (inZBSmall_spec hc2.1)
      (inZBSmall_spec hc3.1) (inZBSmall_spec hc4.1),
      hc0.2, hc1.2, hc2.2, hc3.2, hc4.2, zbToInt_ZB] at hz
    simpa [uRow, dotProduct, Fin.sum_univ_five] using hz
  · fin_cases k
    · exact hcol hp0 htr.1.2 hd0
    · exact hcol hp1 htr.2.1.2 hd1
    · exact hcol hp2 htr.2.2.1.2 hd2
    · exact hcol hp3 htr.2.2.2.1.2 hd3
    · exact hcol hp4 htr.2.2.2.2.1.2 hd4
    · exact hcol hp5 htr.2.2.2.2.2.2 hd5

private lemma g2Row0ZB_spec : g2Row0ZB.Spec (fun k ↦ g2Generators 0 k) := by
  have h0 : intToZB 0 = some ZB := by decide +kernel
  have h1 : intToZB 1 = some (Nat.add ZB 1) := by decide +kernel
  have h2 : intToZB 2 = some (Nat.add ZB 2) := by decide +kernel
  have h3 : intToZB 3 = some (Nat.add ZB 3) := by decide +kernel
  exact ⟨intToZB_eq_some h1, intToZB_eq_some h0, intToZB_eq_some h1,
    intToZB_eq_some h2, intToZB_eq_some h3, intToZB_eq_some h3⟩

private lemma g2Row1ZB_spec : g2Row1ZB.Spec (fun k ↦ g2Generators 1 k) := by
  have h0 : intToZB 0 = some ZB := by decide +kernel
  have h1 : intToZB 1 = some (Nat.add ZB 1) := by decide +kernel
  have h2 : intToZB 2 = some (Nat.add ZB 2) := by decide +kernel
  exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h1,
    intToZB_eq_some h1, intToZB_eq_some h1, intToZB_eq_some h2⟩

private lemma det_g2Generators_gram :
    Matrix.det (Matrix.of g2Generators * (Matrix.of g2Generators)ᵀ) = 48 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_six, g2Generators]

private lemma forceCol3_elim {c : Col3Nat} {k : Col3Nat → Bool} (h : forceCol3 c k = true) :
    ∃ p : Col3Nat, c = p ∧ k p = true := ⟨c, rfl, by rwa [forceCol3_eq] at h⟩

private lemma forceCol4_elim {c : Col4Nat} {k : Col4Nat → Bool} (h : forceCol4 c k = true) :
    ∃ p : Col4Nat, c = p ∧ k p = true := ⟨c, rfl, by rwa [forceCol4_eq] at h⟩

private lemma forceCol5_elim {c : Col5Nat} {k : Col5Nat → Bool} (h : forceCol5 c k = true) :
    ∃ p : Col5Nat, c = p ∧ k p = true := ⟨c, rfl, by rwa [forceCol5_eq] at h⟩

private lemma forceNat_stepL {x : Nat} {k : Nat → StepL} {out : List Nat}
    (h : forceNat x k = .ok out) :
    ∃ y : Nat, x = y ∧ k y = .ok out := ⟨x, rfl, h⟩



private lemma ite_neg_true {α : Type} {t e : α} : (if (!true) = true then t else e) = e := rfl
private lemma ite_neg_false {α : Type} {t e : α} : (if (!false) = true then t else e) = t := rfl
private lemma ite_true_eq {α : Type} {t e : α} : (if true = true then t else e) = t := rfl
private lemma ite_false_eq {α : Type} {t e : α} : (if false = true then t else e) = e := rfl

private lemma checkActiveEdge34_sound
    {B : Mat3x6} {dG : Nat} {adj : Mat3x3}
    (hg : ValidGram 3 B.toMat (gram3 B).toMat adj.toMat (dG : ℤ))
    {bm5 bzb vjMB : Mat3x6Cols}
    (hcols : Col3Spec B.toMat adj.toMat bm5 bzb vjMB)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    {R : Matrix (Fin 3) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {c : Fin 3 → ℤ} {qEdge : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hAc : A *ᵥ c = 0)
    (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qEdge : ℤ))
    {co0 co1 co2 pay : Nat}
    (hc0 : inZBSmall co0 = true ∧ zbToInt co0 = c 0)
    (hc1 : inZBSmall co1 = true ∧ zbToInt co1 = c 1)
    (hc2 : inZBSmall co2 = true ∧ zbToInt co2 = c 2)
    (hok : checkActiveEdge34 dG bzb vjMB co0 co1 co2 qEdge pay = true) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  unfold checkActiveEdge34 at hok
  replace hok := forceNat_elim hok; rcases hok with ⟨sigEnc, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨epsEnc, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j0, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j2, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j3, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j4, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j5, _, hok⟩
  cases hguard : (Nat.beq 48 qEdge && validPerm6 j0 j1 j2 j3 j4 j5)
  · rw [hguard, ite_neg_false] at hok; cases hok
  rw [hguard, ite_neg_true] at hok
  simp only [Bool.and_eq_true, nat_beq_iff] at hguard
  rcases hguard with ⟨hq48, hperm⟩
  rcases validPerm6_spec hperm with ⟨σ, hj0, hj1, hj2, hj3, hj4, hj5⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e0, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e2, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e3, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e4, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e5, _, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨p0, hp0_def, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨p1, hp1_def, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨p2, hp2_def, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨p3, hp3_def, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨p4, hp4_def, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨p5, hp5_def, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨m0, _, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨m1, _, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨m2, _, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨m3, _, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨m4, _, hok⟩
  replace hok := forceCol3_elim hok; rcases hok with ⟨m5, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨base, _, hok⟩
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hr0_ok, hr1_ok⟩
  let ε : Fin 6 → ℤ := ![eSign e0, eSign e1, eSign e2, eSign e3, eSign e4, eSign e5]
  have hε : ∀ k : Fin 6, ε k = 1 ∨ ε k = -1 := by
    intro k; fin_cases k <;> exact eSign_one_or_neg_one _
  let P := signedPermMat σ ε
  let BP : Matrix (Fin 3) (Fin 6) ℤ := B.toMat * P
  have hbzb_col : ∀ k : Fin 6,
      Col3ZBSpec (bzb.col (σ k).val) (fun i ↦ B.toMat i (σ k)) := by
    intro k
    have hs := hcols (σ k)
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hp_spec : ∀ (k : Fin 6) (ek : Nat), ε k = eSign ek →
      Col3ZBSpec (negCol3ZB ek (bzb.col (σ k).val)) (fun i ↦ BP i k) := by
    intro k ek hek
    have h1 := negCol3ZB_spec ek (hbzb_col k)
    have hfn : (fun i ↦ B.toMat i (σ k) * eSign ek) = (fun i ↦ BP i k) := by
      ext i; dsimp [BP, P]; rw [mul_signedPermMat_apply, hek]
    rwa [hfn] at h1
  have hp0 : Col3ZBSpec p0 (fun i ↦ BP i 0) := hp0_def ▸ hj0 ▸ hp_spec 0 e0 rfl
  have hp1 : Col3ZBSpec p1 (fun i ↦ BP i 1) := hp1_def ▸ hj1 ▸ hp_spec 1 e1 rfl
  have hp2 : Col3ZBSpec p2 (fun i ↦ BP i 2) := hp2_def ▸ hj2 ▸ hp_spec 2 e2 rfl
  have hp3 : Col3ZBSpec p3 (fun i ↦ BP i 3) := hp3_def ▸ hj3 ▸ hp_spec 3 e3 rfl
  have hp4 : Col3ZBSpec p4 (fun i ↦ BP i 4) := hp4_def ▸ hj4 ▸ hp_spec 4 e4 rfl
  have hp5 : Col3ZBSpec p5 (fun i ↦ BP i 5) := hp5_def ▸ hj5 ▸ hp_spec 5 e5 rfl
  rcases checkRowU3_sound hc0 hc1 hc2 hp0 hp1 hp2 hp3 hp4 hp5 g2Row0ZB_spec hr0_ok with
    ⟨uRow0, hu0c, hu0B⟩
  rcases checkRowU3_sound hc0 hc1 hc2 hp0 hp1 hp2 hp3 hp4 hp5 g2Row1ZB_spec hr1_ok with
    ⟨uRow1, hu1c, hu1B⟩
  let U' : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![uRow0, uRow1]
  have hU'c : U' *ᵥ c = 0 := by
    ext r; fin_cases r
    · exact hu0c
    · exact hu1c
  have hU'BP : U' * BP = Matrix.of g2Generators := by
    ext r k; fin_cases r
    · simpa [U', Matrix.mul_apply] using hu0B k
    · simpa [U', Matrix.mul_apply] using hu1B k
  have hgram_eq : U' * (gram3 B).toMat * U'ᵀ =
      Matrix.of g2Generators * (Matrix.of g2Generators)ᵀ := by
    have htr : (U' * BP)ᵀ = BPᵀ * U'ᵀ := Matrix.transpose_mul U' BP
    calc
      U' * (gram3 B).toMat * U'ᵀ
        = U' * (BP * BPᵀ) * U'ᵀ := by
            rw [hg.hG, ← gram_mul_signedPermMat B.toMat σ ε hε]
      _ = (U' * BP) * (BPᵀ * U'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (U' * BP) * (U' * BP)ᵀ := by rw [htr]
      _ = _ := by rw [hU'BP]
  have hq_eq48 : c ⬝ᵥ (adj.toMat *ᵥ c) = 48 := by rw [hq_eq, ← hq48]; norm_num
  have hdetU' : Matrix.det (U' * (gram3 B).toMat * U'ᵀ) = c ⬝ᵥ (adj.toMat *ᵥ c) := by
    rw [hgram_eq, det_g2Generators_gram, hq_eq48]
  rcases unimodular_factor_of_det_eq_quad_adj hc_prim (ne_of_gt hg.hdG_pos) hg.hdetG hg.hGadj
      hU'c (by omega) hdetU' with ⟨V', s₀, _, _, hV'U'⟩
  have hAV_inv : (U' * R) * (A * V') = 1 :=
    mul_eq_one_comm_int (right_inv_project hAR hAc hV'U')
  have huP_eq : u * P = (A * V') * Matrix.of g2Generators := by
    calc
      u * P = A * BP := by rw [hu, Matrix.mul_assoc]
      _ = ((A * V') * U') * BP := by rw [project_left_mul_eq hAc hV'U']
      _ = (A * V') * (U' * BP) := Matrix.mul_assoc _ _ _
      _ = (A * V') * Matrix.of g2Generators := by rw [hU'BP]
  have hsub_eq : subtorusFromGenerators (u * P) = g2Subtorus := by
    rw [huP_eq]
    exact subtorusFromGenerators_mul_left_unit (A * V') (U' * R) hAV_inv (Matrix.of g2Generators)
  have hperm_sub := isSignedCoordPerm_subtorusFromGenerators_mul_signedPermMat u σ ε hε
  rwa [hsub_eq] at hperm_sub


/-! ### Section 4: Depth `3` (`d = 3 → 2`) Ellipsoid Loops and `NodeD3Verified` Soundness -/

private lemma forceNat_bind_uncons {x : Nat} {f : Nat → StepL} {k : List Nat → StepL}
    {out : List Nat}
    (h : forceNat x (fun t => match f t with | .fail => StepL.fail | .ok es' => k es') = .ok out) :
    ∃ es',
      forceNat x (fun t => match f t with | .fail => StepL.fail | .ok es' => StepL.ok es') = .ok es' ∧
      k es' = .ok out := by
  dsimp only [forceNat] at h ⊢
  cases hf : f x <;> rw [hf] at h
  · cases h
  · exact ⟨_, rfl, h⟩

private lemma loop_extract_at {loop : Nat → Nat → List Nat → StepL}
    (huncons : ∀ cnt cur es esOut,
      loop (cnt + 1) cur es = .ok esOut →
      ∃ es', loop 1 cur es = .ok es' ∧ loop cnt (cur + 1) es' = .ok esOut) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      loop cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat, loop 1 target esIn = .ok esMid
  | 0, _, _, _, _, _, hlo, hhi => by omega
  | cnt + 1, start, target, es, esOut, hok, hlo, hhi => by
    rcases huncons cnt start es esOut hok with ⟨es', h1, hrest⟩
    by_cases heq : target = start
    · subst heq; exact ⟨es, es', h1⟩
    · exact loop_extract_at huncons cnt (start + 1) target es' esOut hrest (by omega) (by omega)

private lemma sos3Loop0_at (ctx : CtxD3) (mwZB : Mat3x3ZB) (ns : NatSOS3) (rem0 : Nat)
    (fbs : List FastBall3) (sh0 c1 c2 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos3Loop0 ctx mwZB ns rem0 fbs sh0 c1 c2 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos3Loop0 ctx mwZB ns rem0 fbs sh0 c1 c2 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  rcases ctx with ⟨dG, minQ, maxQ, bm5, bzb, vjMB, balls⟩
  rcases mwZB with ⟨mr0, mr1, mr2⟩
  dsimp only [sos3Loop0] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos3Loop1_at (ctx : CtxD3) (mwZB : Mat3x3ZB) (ns : NatSOS3) (rem0 : Nat)
    (fbs : List FastBall3) (sh1 c2 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos3Loop1 ctx mwZB ns rem0 fbs sh1 c2 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos3Loop1 ctx mwZB ns rem0 fbs sh1 c2 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos3Loop1] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma if_neg_forceNat_bind_uncons {b : Bool} {x : Nat} {f : Nat → StepL}
    {k : List Nat → StepL} {out : List Nat}
    (h : (if !b then StepL.fail
          else forceNat x (fun t => match f t with | .fail => StepL.fail | .ok es' => k es')) =
          .ok out) :
    ∃ es',
      (if !b then StepL.fail
       else forceNat x (fun t => match f t with | .fail => StepL.fail | .ok es' => StepL.ok es')) =
        .ok es' ∧
      k es' = .ok out := by
  cases b
  · cases h
  · exact forceNat_bind_uncons h

private lemma sos3Loop2_at (ctx : CtxD3) (mwZB : Mat3x3ZB) (ns : NatSOS3) (rem0 : Nat)
    (fbs : List FastBall3) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos3Loop2 ctx mwZB ns rem0 fbs cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos3Loop2 ctx mwZB ns rem0 fbs 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos3Loop2] at hok ⊢
  rcases if_neg_forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma if_neg_stepL_ok {b : Bool} {k : StepL} {out : List Nat}
    (h : (if !b then StepL.fail else k) = .ok out) :
    b = true ∧ k = .ok out := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

private lemma runD3LinesLoop_uncons (adj3M : Mat3x3) (ctx : CtxD3)
    (w0 : Nat × Nat × Nat) (ws : List (Nat × Nat × Nat))
    (Mw0 : Mat3x3) (sos0 : SOS3) (ss : List (Mat3x3 × SOS3))
    (es esOut : List Nat)
    (hok : runD3LinesLoop adj3M ctx (w0 :: ws) ((Mw0, sos0) :: ss) es = .ok esOut) :
    ∃ (mwZB : Mat3x3ZB) (ns : NatSOS3)
      (fbs : List FastBall3) (rem0 rad2 cnt2 : Nat) (es' : List Nat),
      checkSublat3 w0 Mw0 = true ∧
      checkSOS3 (quadAdj3 Mw0 adj3M) sos0 = true ∧
      mat3ToZB Mw0 = some mwZB ∧
      toNatSOS3 sos0 = some ns ∧
      rem0 = Nat.mul ns.S ctx.maxQ ∧
      isqrtChecked (Nat.div rem0 ns.a2) = some rad2 ∧
      Nat.add (Nat.div rad2 ns.l22) 1 = cnt2 ∧
      fbs = (ctx.balls.map fun b =>
        let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
        let c0 := Vec3.mk Mw0.r0.a0 Mw0.r1.a0 Mw0.r2.a0
        let c1 := Vec3.mk Mw0.r0.a1 Mw0.r1.a1 Mw0.r2.a1
        let c2 := Vec3.mk Mw0.r0.a2 Mw0.r1.a2 Mw0.r2.a2
        FastBall3.mk
          (intModNat (dot3 c0 thV) 1024) (intModNat (dot3 c1 thV) 1024)
          (intModNat (dot3 c2 thV) 1024)
          (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) 0) ∧
      sos3Loop2 ctx mwZB ns rem0 fbs cnt2 ZB es = .ok es' ∧
      runD3LinesLoop adj3M ctx ws ss es' = .ok esOut := by
  rw [runD3LinesLoop.eq_2] at hok
  rcases if_neg_stepL_ok hok with ⟨hsub, hok⟩
  rcases if_neg_stepL_ok hok with ⟨hsos, hok⟩
  cases hmw : mat3ToZB Mw0 <;> rw [hmw] at hok
  · cases hok
  rename_i mwZB
  cases hns : toNatSOS3 sos0 <;> rw [hns] at hok
  · cases hok
  rename_i ns
  dsimp (config := { zeta := false }) only at hok
  rcases if_neg_stepL_ok hok with ⟨_, hok⟩
  dsimp only at hok
  cases hsq : isqrtChecked (Nat.div (Nat.mul ns.S ctx.maxQ) ns.a2) <;> rw [hsq] at hok
  · cases hok
  rename_i rad2
  dsimp (config := { zeta := false }) only at hok
  rcases forceNat_stepL hok with ⟨cnt2, hcnt2, hok⟩
  cases hloop : sos3Loop2 ctx mwZB ns (Nat.mul ns.S ctx.maxQ)
      (ctx.balls.map fun b =>
        let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
        let c0 := Vec3.mk Mw0.r0.a0 Mw0.r1.a0 Mw0.r2.a0
        let c1 := Vec3.mk Mw0.r0.a1 Mw0.r1.a1 Mw0.r2.a1
        let c2 := Vec3.mk Mw0.r0.a2 Mw0.r1.a2 Mw0.r2.a2
        FastBall3.mk
          (intModNat (dot3 c0 thV) 1024) (intModNat (dot3 c1 thV) 1024)
          (intModNat (dot3 c2 thV) 1024)
          (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) 0) cnt2 ZB es <;> rw [hloop] at hok
  · cases hok
  rename_i es'
  dsimp (config := { zeta := false }) only at hok
  exact ⟨mwZB, ns, _, _, rad2, cnt2, es',
    hsub, hsos, rfl, rfl, rfl, hsq, hcnt2, rfl, hloop, hok⟩

private lemma runD3LinesLoop_mem (adj3M : Mat3x3) (ctx : CtxD3) :
    ∀ (ws : List (Nat × Nat × Nat)) (subs : List (Mat3x3 × SOS3))
      (es esOut : List Nat) (w : Nat × Nat × Nat),
      runD3LinesLoop adj3M ctx ws subs es = .ok esOut →
      w ∈ ws →
      ∃ (Mw : Mat3x3) (sos : SOS3) (mwZB : Mat3x3ZB) (ns : NatSOS3)
        (fbs : List FastBall3) (rem0 rad2 cnt2 : Nat) (esIn es2Out : List Nat),
        checkSublat3 w Mw = true ∧
        checkSOS3 (quadAdj3 Mw adj3M) sos = true ∧
        mat3ToZB Mw = some mwZB ∧
        toNatSOS3 sos = some ns ∧
        rem0 = Nat.mul ns.S ctx.maxQ ∧
        isqrtChecked (Nat.div rem0 ns.a2) = some rad2 ∧
        Nat.add (Nat.div rad2 ns.l22) 1 = cnt2 ∧
        fbs = (ctx.balls.map fun b =>
          let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
          let c0 := Vec3.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0
          let c1 := Vec3.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1
          let c2 := Vec3.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2
          FastBall3.mk
            (intModNat (dot3 c0 thV) 1024) (intModNat (dot3 c1 thV) 1024)
            (intModNat (dot3 c2 thV) 1024)
            (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) 0) ∧
        sos3Loop2 ctx mwZB ns rem0 fbs cnt2 ZB esIn = .ok es2Out
  | [], _, _, _, _, _, hw => by cases hw
  | _ :: _, [], _, _, _, hok, _ => by cases hok
  | w0 :: ws, (Mw0, sos0) :: ss, es, esOut, w, hok, hw => by
    rcases runD3LinesLoop_uncons adj3M ctx w0 ws Mw0 sos0 ss es esOut hok with
      ⟨mwZB, ns, fbs, rem0, rad2, cnt2, es',
       hsub, hsos, hmw, hns, hrem0, hsq, hcnt2, hfbs, hloop, hrest_ok⟩
    rcases List.mem_cons.mp hw with rfl | hrest
    · exact ⟨Mw0, sos0, mwZB, ns, fbs, rem0, rad2, cnt2, es, es',
        hsub, hsos, hmw, hns, hrem0, hsq, hcnt2, hfbs, hloop⟩
    · exact runD3LinesLoop_mem adj3M ctx ws ss es' esOut w hrest_ok hrest

private lemma d3_maxQ_bound {B : Mat3x6} {dG : Nat} {adj : Mat3x3} {b0 : Ball3}
    (hg : ValidGram 3 B.toMat (gram3 B).toMat adj.toMat (dG : ℤ))
    (hb0 : checkBall3 B dG adj b0 = true)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    {R : Matrix (Fin 3) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {c : Fin 3 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hnum : 1 ≤ dG * 3 * b0.rden) (hden : 1 ≤ 12 * b0.rnum) :
    qNat ≤ (dG * 3 * b0.rden - 1) / (12 * b0.rnum) := by
  by_contra hgt
  push Not at hgt
  have hmul := mul_le_of_div_pred_lt hnum hden hgt
  rcases checkBall3_sound hg hb0 with ⟨_, hrden, hb_cols⟩
  let θ : Fin 3 → ℝ := ![(b0.th0 : ℝ) / 1024, (b0.th1 : ℝ) / 1024, (b0.th2 : ℝ) / 1024]
  rcases hg.exists_approx_d3 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq θ with
    ⟨φ, z, _, hη_bd⟩
  apply hno_pt
  apply exists_fifth_point_of_col_bounds hu θ φ z
  apply hb_cols
  have hhalf : distInt (vecIntToReal c ⬝ᵥ θ) ≤ 1 / 2 := distInt_le_half _
  have hnn : 0 ≤ distInt (vecIntToReal c ⬝ᵥ θ) := by
    rcases exists_abs_sub_int_eq_distInt (vecIntToReal c ⬝ᵥ θ) with ⟨k, hk⟩
    rw [← hk]; exact abs_nonneg _
  have hsq : (distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 ≤ 3 / 12 := by nlinarith
  have hdGR_nn : (0 : ℝ) ≤ (dG : ℝ) / (qNat : ℝ) := by positivity
  have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
  have hrdenR : (0 : ℝ) < (b0.rden : ℝ) := by exact_mod_cast hrden
  have hmulR : (dG : ℝ) * 3 * (b0.rden : ℝ) ≤ (qNat : ℝ) * (12 * (b0.rnum : ℝ)) := by
    exact_mod_cast hmul
  have hcap : (3 / 12) * ((dG : ℝ) / (qNat : ℝ)) ≤ (b0.rnum : ℝ) / (b0.rden : ℝ) := by
    rw [le_div_iff₀ hrdenR]
    have hpos_f : (0 : ℝ) < 12 * (qNat : ℝ) := by positivity
    apply le_of_mul_le_mul_right _ hpos_f
    have h1 : (3 / 12) * ((dG : ℝ) / (qNat : ℝ)) * (b0.rden : ℝ) * (12 * (qNat : ℝ)) =
        (dG : ℝ) * 3 * (b0.rden : ℝ) := by
      field_simp [ne_of_gt hqR]
    linarith
  calc
    _ ≤ (distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 * ((dG : ℝ) / (qNat : ℝ)) := by
          simpa using hη_bd
    _ ≤ (3 / 12) * ((dG : ℝ) / (qNat : ℝ)) := mul_le_mul_of_nonneg_right hsq hdGR_nn
    _ ≤ (b0.rnum : ℝ) / (b0.rden : ℝ) := hcap

private theorem sixTorus_d3_node_sound
    {nd : NodeD3} (hver : NodeD3Verified nd)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    {R : Matrix (Fin 3) (Fin 2) ℤ} (hu : u = A * nd.B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    (hmin_parent : ∀ c' : Fin 3 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 →
      (3 * nd.dG * nd.minMNum : ℤ) ≤ (4 * nd.minMDen : ℤ) * (c' ⬝ᵥ (nd.adj.toMat *ᵥ c'))) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  rcases hver with ⟨balls, subs, es, hfull⟩
  unfold checkD3FullNode at hfull
  extract_lets at hfull
  cases hgi : checkGramInv3 (gram3 nd.B) nd.adj nd.dG
  · rw [hgi, ite_neg_false] at hfull; cases hfull
  rw [hgi, ite_neg_true] at hfull
  cases hba : balls.all (checkBall3 nd.B nd.dG nd.adj)
  · rw [hba, ite_neg_false] at hfull; cases hfull
  rw [hba, ite_neg_true] at hfull
  rcases checkGramInv3_spec hgi with ⟨hdG_ge1, hdetG, hGadj, hadjG, hadjSym⟩
  have hg : ValidGram 3 nd.B.toMat (gram3 nd.B).toMat nd.adj.toMat (nd.dG : ℤ) :=
    ⟨gram3_toMat nd.B, by omega, hdetG, hGadj, hadjG, hadjSym⟩
  have hballs : ∀ b ∈ balls, checkBall3 nd.B nd.dG nd.adj b = true := List.all_eq_true.mp hba
  cases hctx : buildCtxD3 nd balls <;> rw [hctx] at hfull
  · cases hfull
  rename_i ctx
  dsimp (config := { zeta := false }) only at hfull
  unfold buildCtxD3 at hctx
  cases hmden : Nat.ble 1 nd.minMDen
  · rw [hmden, ite_neg_false] at hctx; cases hctx
  rw [hmden, ite_neg_true] at hctx
  have hmden_ge1 : 1 ≤ nd.minMDen := nat_ble_iff.mp hmden
  cases hballs_case : balls <;> rw [hballs_case] at hctx
  · cases hctx
  rename_i b0 bsRest
  cases hcols_opt : buildMat3x6Cols nd.B nd.adj <;> rw [hcols_opt] at hctx
  · cases hctx
  rename_i colsTuple
  rcases colsTuple with ⟨bm5, bzb, vjMB⟩
  dsimp only at hctx
  cases hnhi : (!Nat.ble 1 (nd.dG * 3 * b0.rden) || !Nat.ble 1 (12 * b0.rnum))
  · rw [hnhi, ite_false_eq] at hctx
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_iff] at hnhi
    injection hctx with hctx_eq
    have hcols := buildMat3x6Cols_spec hcols_opt
    rcases hg.exists_shortest_primitive_kernel (by omega) hAR with
      ⟨cOrig₀, qNat, hq_ge1, hcOrig₀_prim, hAc₀, hq₀_eq, _⟩
    have hminQ_le : ctx.minQ ≤ qNat := by
      have h1 := hmin_parent cOrig₀ hcOrig₀_prim.1 hAc₀
      rw [hq₀_eq] at h1
      have h1N : 3 * nd.dG * nd.minMNum ≤ (4 * nd.minMDen) * qNat := by exact_mod_cast h1
      rw [← hctx_eq]; dsimp only
      simp only [nat_div_eq, nat_add_eq, nat_sub_eq]
      exact div_ceil_le_of_mul_le (by omega) h1N
    have hmaxQ_ge : qNat ≤ ctx.maxQ := by
      have hb0_ok : checkBall3 nd.B nd.dG nd.adj b0 = true :=
        hballs b0 (by rw [hballs_case]; exact List.mem_cons_self)
      rw [← hctx_eq]; dsimp only
      simp only [nat_div_eq, nat_sub_eq]
      exact d3_maxQ_bound hg hb0_ok hu hAR hno_pt hcOrig₀_prim hq_ge1 hAc₀ hq₀_eq
        hnhi.1 hnhi.2
    cases hpruned : Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ
    · rw [hpruned, ite_false_eq] at hfull
      cases hrun : runD3LinesLoop nd.adj ctx (validD3Lines nd.B) subs es <;> rw [hrun] at hfull
      · cases hfull
      rename_i esFinal
      clear hfull
      rcases validD3Lines_complete hcOrig₀_prim hAc₀ (hu ▸ hind) with ⟨w, hw_mem, z₀, hz₀⟩
      rcases runD3LinesLoop_mem nd.adj ctx (validD3Lines nd.B) subs es esFinal w hrun hw_mem with
        ⟨Mw, sos, mwZB, ns, fbs, rem0, rad2, cnt2, esIn, es2Out,
         hsub, hsos, hmw, hns, hrem0_def, hsq2, hcnt2_def, hfbs_def, hloop2⟩
      clear hrun
      rcases checkSublat3_sound hsub hcOrig₀_prim hz₀ with ⟨cSub₀, hcSub₀_prim, hMw₀⟩
      have hex_norm : ∃ cSub cOrig : Fin 3 → ℤ,
          LexPos3 cSub ∧ IsPrimitiveIntVec cSub ∧ IsPrimitiveIntVec cOrig ∧
          Mw.toMat *ᵥ cSub = cOrig ∧ A *ᵥ cOrig = 0 ∧
          cOrig ⬝ᵥ (nd.adj.toMat *ᵥ cOrig) = (qNat : ℤ) := by
        rcases lexPos3_or_neg hcSub₀_prim.1 with hpos | hneg
        · exact ⟨cSub₀, cOrig₀, hpos, hcSub₀_prim, hcOrig₀_prim, hMw₀, hAc₀, hq₀_eq⟩
        · refine ⟨-cSub₀, -cOrig₀, hneg, isPrimitiveIntVec_neg hcSub₀_prim,
            isPrimitiveIntVec_neg hcOrig₀_prim,
            by rw [Matrix.mulVec_neg, hMw₀],
            by rw [Matrix.mulVec_neg, hAc₀, neg_zero], ?_⟩
          rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hq₀_eq]
      rcases hex_norm with ⟨cSub, cOrig, hlex, hcSub_prim, hcOrig_prim, hMw_c, hAc, hq_eq⟩
      rcases checkSOS3_spec hsos with ⟨hS_ge1, halpha_ge1, hLdiag, hLtri, hsos_id⟩
      rcases toNatSOS3_eq_some hLdiag hns with
        ⟨hS_eq, ha0_eq, ha1_eq, ha2_eq, hl00_s, hl11_s, hl22_s, hl01_s, hl02_s, hl12_s⟩
      have hadjW_eval : cSub ⬝ᵥ ((quadAdj3 Mw nd.adj).toMat *ᵥ cSub) = (qNat : ℤ) := by
        rw [quadAdj3_toMat, quad_congr_eval, hMw_c, hq_eq]
      let L0 : ℤ := (ns.l00 : ℤ) * cSub 0 + (zbToInt ns.l01 * cSub 1 + zbToInt ns.l02 * cSub 2)
      let L1 : ℤ := (ns.l11 : ℤ) * cSub 1 + zbToInt ns.l12 * cSub 2
      let L2 : ℤ := (ns.l22 : ℤ) * cSub 2
      let T0 : ℕ := ns.a0 * (L0.natAbs * L0.natAbs)
      let T1 : ℕ := ns.a1 * (L1.natAbs * L1.natAbs)
      let T2 : ℕ := ns.a2 * (L2.natAbs * L2.natAbs)
      have hSOS_nat : T0 + T1 + T2 = ns.S * qNat := by
        have hid := hsos_id cSub
        rw [hadjW_eval, Fin.sum_univ_three] at hid
        have hr0 : (sos.L.toMat 0) ⬝ᵥ cSub = L0 := by
          simp [dotProduct, Fin.sum_univ_three, ← hl00_s.2.2, ← hl01_s.2, ← hl02_s.2]; ring
        have hr1 : (sos.L.toMat 1) ⬝ᵥ cSub = L1 := by
          have h10 := hLtri 1 0 (by decide)
          simp [dotProduct, Fin.sum_univ_three, h10, ← hl11_s.2.2, ← hl12_s.2]; ring
        have hr2 : (sos.L.toMat 2) ⬝ᵥ cSub = L2 := by
          have h20 := hLtri 2 0 (by decide); have h21 := hLtri 2 1 (by decide)
          simp [L2, dotProduct, Fin.sum_univ_three, h20, h21, ← hl22_s.2.2]
        rw [hr0, hr1, hr2] at hid
        dsimp [SOS3.alpha] at hid
        rw [← hS_eq, ← ha0_eq, ← ha1_eq, ← ha2_eq] at hid
        have hsqZ : ∀ (a : ℕ) (L : ℤ), (a : ℤ) * L ^ 2 = ((a * (L.natAbs * L.natAbs) : ℕ) : ℤ) := by
          intro a L; push_cast; rw [← sq, sq_abs]
        rw [hsqZ, hsqZ, hsqZ] at hid
        exact_mod_cast hid.symm
      have hSq_le_rem0 : ns.S * qNat ≤ rem0 := by
        rw [hrem0_def, nat_mul_eq]; exact Nat.mul_le_mul_left ns.S hmaxQ_ge
      -- Step `c2` (`sos3Loop2`):
      have ha2_ge1 : 1 ≤ ns.a2 := by rw [ha2_eq]; simpa [SOS3.alpha] using halpha_ge1 2
      have ha1_ge1 : 1 ≤ ns.a1 := by rw [ha1_eq]; simpa [SOS3.alpha] using halpha_ge1 1
      have ha0_ge1 : 1 ≤ ns.a0 := by rw [ha0_eq]; simpa [SOS3.alpha] using halpha_ge1 0
      have hL2_abs : |L2| ≤ (rad2 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha2_ge1 (by omega : T2 ≤ rem0) hsq2
      rcases outer_coord_in_range hl22_s.1 hlex.1 hL2_abs with ⟨c2b, hc2b_int, hc2b_lo, hc2b_hi⟩
      have hc2_cnt : c2b < ZB + cnt2 := by
        rw [← hcnt2_def]; simpa only [nat_add_eq, nat_div_eq] using hc2b_hi
      rcases sos3Loop2_at ctx mwZB ns rem0 fbs cnt2 ZB c2b
          esIn es2Out hloop2 hc2b_lo hc2_cnt with ⟨es2In, es2Mid, hstep2⟩
      clear hloop2
      unfold sos3Loop2 at hstep2
      cases hzb2 : inZBSmall c2b
      · rw [hzb2, ite_neg_false] at hstep2; cases hstep2
      rw [hzb2, ite_neg_true] at hstep2
      extract_lets lva2 hz2 at hstep2
      replace hstep2 := forceNat_stepL hstep2; rcases hstep2 with ⟨term2, hterm2_def, hstep2⟩
      extract_lets res2 at hstep2
      cases hres2 : res2 <;> rw [hres2] at hstep2
      · cases hstep2
      rename_i es2Res
      clear hstep2
      dsimp (config := { zeta := false }) only [res2] at hres2
      have hterm2_eq : term2 = T2 := by
        rw [← hterm2_def]
        dsimp only [lva2, T2]
        rw [nat_mul_eq, nat_mul_eq, nat_mul_eq, biasAbs_eq_natAbs hc2b_int]
        have hL2_nat : L2.natAbs = (cSub 2).natAbs * ns.l22 := by
          dsimp [L2]; rw [Int.natAbs_mul, Int.natAbs_natCast]; ring
        rw [hL2_nat]
      subst hterm2_eq
      rw [nat_ble_iff.mpr (by omega : T2 ≤ rem0), ite_true_eq] at hres2
      replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨rem1, hrem1_def, hres2⟩
      have hrem1_eq : rem1 = rem0 - T2 := by rw [← hrem1_def, nat_sub_eq]
      cases hsq1 : isqrtChecked (Nat.div rem1 ns.a1) <;> rw [hsq1] at hres2
      · cases hres2
      rename_i rad1
      dsimp (config := { zeta := false }) only at hres2
      replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨sh1, hsh1_def, hres2⟩
      cases hsb1 : sosBoundsOpt rad1 ns.l11 sh1 hz2 <;> rw [hsb1] at hres2
      · cases hres2
      rename_i bnd1
      rcases bnd1 with ⟨cnt1, lo1⟩
      dsimp (config := { zeta := false }) only at hres2
      -- Step `c1` (`sos3Loop1`):
      have hsh1_eq : zbToInt sh1 = zbToInt ns.l12 * cSub 2 := by
        rw [← hsh1_def]
        rcases biasMulAdd_spec ZB ns.l12 c2b (by simp) (inZBSmall_spec hl12_s.1)
          (inZBSmall_spec hzb2) with ⟨he, _⟩
        rw [he, zbToInt_ZB, zero_add, hl12_s.2, hc2b_int]
      have hL1_abs : |L1| ≤ (rad1 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha1_ge1 (by omega : T1 ≤ rem1) hsq1
      have hhz2_imp : hz2 = true → 0 ≤ cSub 1 := by
        intro hh
        have hc20 : cSub 2 = 0 := by rw [← hc2b_int, nat_beq_iff.mp hh, zbToInt_ZB]
        exact hlex.2.1 hc20
      rcases (sosBoundsOpt_eq_some hsb1).2.2.2.2 (cSub 1) (by dsimp [L1] at hL1_abs; rwa [hsh1_eq])
          hhz2_imp with ⟨c1b, hc1b_int, hzb1, hc1b_lo, hc1b_hi⟩
      rcases sos3Loop1_at ctx mwZB ns rem0 fbs sh1 c2b rem1 hz2 cnt1 lo1 c1b es2In es2Res
          hres2 hc1b_lo hc1b_hi with ⟨es1In, es1Mid, hstep1⟩
      clear hres2
      unfold sos3Loop1 at hstep1
      extract_lets lv_b1 lva1 hz1 at hstep1
      replace hstep1 := forceNat_stepL hstep1; rcases hstep1 with ⟨term1, hterm1_def, hstep1⟩
      extract_lets res1 at hstep1
      cases hres1 : res1 <;> rw [hres1] at hstep1
      · cases hstep1
      rename_i es1Res
      clear hstep1
      dsimp (config := { zeta := false }) only [res1] at hres1
      have hsh1_shift : inZBShift sh1 = true := (sosBoundsOpt_eq_some hsb1).2.2.1
      have hterm1_eq : term1 = T1 := by
        rw [← hterm1_def]
        dsimp only [lva1, lv_b1]
        have habs1 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l11 c1b) sh1) (Nat.mul ZB ns.l11)) =
            L1.natAbs := by
          have hZ := biasLinear_abs_spec hl11_s.2.1 hzb1 hsh1_shift
          rw [hc1b_int, hsh1_eq, ← Int.natCast_natAbs L1] at hZ
          exact_mod_cast hZ
        rw [habs1, nat_mul_eq, nat_mul_eq]
      subst hterm1_eq
      rw [nat_ble_iff.mpr (by omega : T1 ≤ rem1), ite_true_eq] at hres1
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨rem_last, hrem_last_def, hres1⟩
      have hrem_last_eq : rem_last = rem1 - T1 := by rw [← hrem_last_def, nat_sub_eq]
      cases hsq0 : isqrtChecked (Nat.div rem_last ns.a0) <;> rw [hsq0] at hres1
      · cases hres1
      rename_i rad0
      dsimp (config := { zeta := false }) only at hres1
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨s0_1, hs0_1_def, hres1⟩
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨sh0, hsh0_def, hres1⟩
      cases hsb0 : sosBoundsOpt rad0 ns.l00 sh0 hz1 <;> rw [hsb0] at hres1
      · cases hres1
      rename_i bnd0
      rcases bnd0 with ⟨cnt0, lo0⟩
      dsimp (config := { zeta := false }) only at hres1
      -- Step `c0` (`sos3Loop0`):
      have hsh0_eq : zbToInt sh0 = zbToInt ns.l01 * cSub 1 + zbToInt ns.l02 * cSub 2 := by
        rw [← hsh0_def, ← hs0_1_def]
        rcases biasMulAdd_spec ZB ns.l01 c1b (by simp) (inZBSmall_spec hl01_s.1)
          (inZBSmall_spec hzb1) with ⟨he1, hb1⟩
        simp only [zbToInt_ZB, abs_zero, zero_add] at he1 hb1
        rcases biasMulAdd_spec (biasMulAdd ZB ns.l01 c1b) ns.l02 c2b (by omega)
          (inZBSmall_spec hl02_s.1) (inZBSmall_spec hzb2) with ⟨he2, _⟩
        rw [he2, he1, hl01_s.2, hl02_s.2, hc1b_int, hc2b_int]
      have hL0_abs : |L0| ≤ (rad0 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha0_ge1 (by omega : T0 ≤ rem_last) hsq0
      have hhz1_pos : hz1 = true → 0 < cSub 0 := by
        intro hh
        dsimp [hz1, hz2] at hh
        rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at hh
        have hc20 : cSub 2 = 0 := by rw [← hc2b_int, hh.1, zbToInt_ZB]
        have hc10 : cSub 1 = 0 := by rw [← hc1b_int, hh.2, zbToInt_ZB]
        exact hlex.2.2 ⟨hc20, hc10⟩
      rcases (sosBoundsOpt_eq_some hsb0).2.2.2.2 (cSub 0) (by dsimp [L0] at hL0_abs; rwa [hsh0_eq])
          (fun hh ↦ le_of_lt (hhz1_pos hh)) with ⟨c0b, hc0b_int, hzb0, hc0b_lo, hc0b_hi⟩
      rcases sos3Loop0_at ctx mwZB ns rem0 fbs sh0 c1b c2b rem_last hz1 cnt0 lo0 c0b es1In es1Res
          hres1 hc0b_lo hc0b_hi with ⟨es0In, es0Mid, hstep0⟩
      clear hres1
      have hctx_eta : ctx = ⟨nd.dG, ctx.minQ, ctx.maxQ, bm5, bzb, vjMB, b0 :: bsRest⟩ := by
        rw [← hctx_eq]
      have hctx_balls_dG : ctx.balls = b0 :: bsRest ∧ ctx.dG = nd.dG := by
        rw [← hctx_eq]; exact ⟨rfl, rfl⟩
      have hfbs_eq : fbs = ((b0 :: bsRest).map fun b =>
          let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
          let c0 := Vec3.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0
          let c1 := Vec3.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1
          let c2 := Vec3.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2
          FastBall3.mk (intModNat (dot3 c0 thV) 1024) (intModNat (dot3 c1 thV) 1024)
            (intModNat (dot3 c2 thV) 1024) (1048576 * (3 * b.rnum)) (3 * nd.dG * b.rden) 0) := by
        rw [hfbs_def, hctx_balls_dG.1, hctx_balls_dG.2]
      rw [hctx_eta] at hstep0
      rcases hmw_eta : mwZB with ⟨mr0, mr1, mr2⟩
      rw [hmw_eta] at hstep0
      unfold sos3Loop0 at hstep0
      dsimp (config := { zeta := false }) only at hstep0
      extract_lets lv_b0 lva0 at hstep0
      replace hstep0 := forceNat_stepL hstep0; rcases hstep0 with ⟨term0, hterm0_def, hstep0⟩
      extract_lets _ res0 at hstep0
      cases hres0 : res0 <;> rw [hres0] at hstep0
      · cases hstep0
      rename_i es0Res
      clear hstep0
      dsimp (config := { zeta := false }) only [res0] at hres0
      have hsh0_shift : inZBShift sh0 = true := (sosBoundsOpt_eq_some hsb0).2.2.1
      have hterm0_eq : term0 = T0 := by
        rw [← hterm0_def]
        dsimp only [lva0, lv_b0]
        have habs0 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)) =
            L0.natAbs := by
          have hZ := biasLinear_abs_spec hl00_s.2.1 hzb0 hsh0_shift
          rw [hc0b_int, hsh0_eq, ← Int.natCast_natAbs L0] at hZ
          exact_mod_cast hZ
        rw [habs0, nat_mul_eq, nat_mul_eq]
      subst hterm0_eq
      rw [nat_ble_iff.mpr (by omega : T0 ≤ rem_last), ite_true_eq] at hres0
      have hnot_zero : (hz1 && Nat.beq c0b ZB) = false := by
        by_contra htr
        have ht := Bool.eq_true_of_not_eq_false htr
        rw [Bool.and_eq_true, nat_beq_iff] at ht
        have hpos := hhz1_pos ht.1
        rw [← hc0b_int, ht.2, zbToInt_ZB] at hpos; omega
      rw [hnot_zero, ite_false_eq] at hres0
      cases hgcd_sub : gcd3Opt (biasAbs c0b) (biasAbs c1b) (biasAbs c2b) <;> rw [hgcd_sub] at hres0
      · cases hres0
      rename_i gSub
      dsimp (config := { zeta := false }) only at hres0
      have hgSub1 : gSub = 1 :=
        gcd3Opt_eq_one_of_primitive hcSub_prim hc0b_int hc1b_int hc2b_int hgcd_sub
      rw [hgSub1, (by rfl : Nat.beq 1 1 = true), ite_neg_true] at hres0
      have hnumQ_eq : Nat.sub rem0 (Nat.sub rem_last T0) = ns.S * qNat := by
        rw [nat_sub_eq, nat_sub_eq]; omega
      have hmodS : Nat.beq (Nat.mod (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S) 0 = true := by
        rw [hnumQ_eq, nat_mod_eq, Nat.mul_mod_right]; rfl
      change (if (!Nat.beq (Nat.mod (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S) 0) = true
        then StepL.fail else _) = _ at hres0
      rw [hmodS, ite_neg_true] at hres0
      replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨qNat', hqNat'_def, hres0⟩
      have hqNat'_eq : qNat' = qNat := by
        change Nat.div (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S = qNat' at hqNat'_def
        rw [← hqNat'_def, hnumQ_eq, nat_div_eq]; exact Nat.mul_div_right qNat (by omega)
      rw [hqNat'_eq] at hres0
      have hq_range : (Nat.ble ctx.minQ qNat && Nat.ble qNat ctx.maxQ) = true := by
        rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff]; exact ⟨hminQ_le, hmaxQ_ge⟩
      rw [hq_range, ite_neg_true] at hres0
      cases hkill : killedByBalls3 (Nat.mod c0b 1024) (Nat.mod c1b 1024) (Nat.mod c2b 1024) qNat fbs
      · rw [hkill, ite_false_eq] at hres0
        replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co0, hco0_def, hres0⟩
        replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co1, hco1_def, hres0⟩
        replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co2, hco2_def, hres0⟩
        cases hco_zb : (inZBSmall co0 && inZBSmall co1 && inZBSmall co2)
        · rw [hco_zb, ite_neg_false] at hres0; cases hres0
        rw [hco_zb, ite_neg_true] at hres0
        have hco_s : inZBSmall co0 = true ∧ inZBSmall co1 = true ∧ inZBSmall co2 = true := by
          simp only [Bool.and_eq_true] at hco_zb; exact ⟨hco_zb.1.1, hco_zb.1.2, hco_zb.2⟩
        have hmw_s := mat3ToZB_eq_some hmw
        rw [hmw_eta] at hmw_s
        rcases hmw_s with ⟨hmr0, hmr1, hmr2⟩
        have hco0_int : zbToInt co0 = cOrig 0 := by
          rw [← hco0_def]
          rw [biasDot3_spec (inZBSmall_spec hmr0.1.1) (inZBSmall_spec hmr0.2.1.1)
            (inZBSmall_spec hmr0.2.2.1) (inZBSmall_spec hzb0) (inZBSmall_spec hzb1)
            (inZBSmall_spec hzb2), hmr0.1.2, hmr0.2.1.2, hmr0.2.2.2, hc0b_int, hc1b_int, hc2b_int,
            ← hMw_c]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mat3x3.toMat, Vec3.toFin]
        have hco1_int : zbToInt co1 = cOrig 1 := by
          rw [← hco1_def]
          rw [biasDot3_spec (inZBSmall_spec hmr1.1.1) (inZBSmall_spec hmr1.2.1.1)
            (inZBSmall_spec hmr1.2.2.1) (inZBSmall_spec hzb0) (inZBSmall_spec hzb1)
            (inZBSmall_spec hzb2), hmr1.1.2, hmr1.2.1.2, hmr1.2.2.2, hc0b_int, hc1b_int, hc2b_int,
            ← hMw_c]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mat3x3.toMat, Vec3.toFin]
        have hco2_int : zbToInt co2 = cOrig 2 := by
          rw [← hco2_def]
          rw [biasDot3_spec (inZBSmall_spec hmr2.1.1) (inZBSmall_spec hmr2.2.1.1)
            (inZBSmall_spec hmr2.2.2.1) (inZBSmall_spec hzb0) (inZBSmall_spec hzb1)
            (inZBSmall_spec hzb2), hmr2.1.2, hmr2.2.1.2, hmr2.2.2.2, hc0b_int, hc1b_int, hc2b_int,
            ← hMw_c]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mat3x3.toMat, Vec3.toFin]
        cases hgcd_orig : gcd3Opt (biasAbs co0) (biasAbs co1) (biasAbs co2) <;> rw [hgcd_orig] at hres0
        · cases hres0
        rename_i gOrig
        dsimp (config := { zeta := false }) only at hres0
        have hgOrig1 : gOrig = 1 :=
          gcd3Opt_eq_one_of_primitive hcOrig_prim hco0_int hco1_int hco2_int hgcd_orig
        rw [hgOrig1, (by rfl : Nat.beq 1 1 = true), ite_neg_true] at hres0
        cases hpi : piC3Mat bm5 (Nat.mod co0 5) (Nat.mod co1 5) (Nat.mod co2 5) <;> rw [hpi] at hres0
        · cases hres0
        rename_i m2
        dsimp (config := { zeta := false }) only at hres0
        have hpi_s := piC3Mat_eq_some_spec (bm5_toZMod5_of_col3Spec hcols) hAc (hu ▸ hind)
          (zb_mod5_lt_and_cast hco0_int) (zb_mod5_lt_and_cast hco1_int)
          (zb_mod5_lt_and_cast hco2_int) hpi
        rw [hpi_s.2.2, ite_neg_true] at hres0
        cases es0In <;> [cases hres0; skip]
        rename_i e certRest
        dsimp (config := { zeta := false }) only at hres0
        extract_lets tag at hres0
        replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨pay, _, hres0⟩
        dsimp only at hres0
        cases htag1 : Nat.beq tag 1
        · rw [htag1, ite_false_eq] at hres0
          cases htag2 : Nat.beq tag 2
          · rw [htag2, ite_false_eq, ite_false_eq] at hres0; cases hres0
          · rw [htag2, ite_true_eq] at hres0
            cases hedge : checkActiveEdge34 nd.dG bzb vjMB co0 co1 co2 qNat pay
            · rw [hedge, ite_false_eq] at hres0; cases hres0
            · exact checkActiveEdge34_sound hg hcols hu hAR hcOrig_prim hAc hq_eq
                ⟨hco_s.1, hco0_int⟩ ⟨hco_s.2.1, hco1_int⟩ ⟨hco_s.2.2, hco2_int⟩ hedge
        · rw [htag1, ite_true_eq] at hres0
          cases hrat : checkLiftedRat3 bzb co0 co1 co2 pay
          · rw [hrat, ite_false_eq] at hres0; cases hres0
          · exact False.elim (hno_pt (checkLiftedRat3_sound hg hcols hu hAR hcOrig_prim hq_ge1
              hAc hq_eq ⟨hco_s.1, hco0_int⟩ ⟨hco_s.2.1, hco1_int⟩ ⟨hco_s.2.2, hco2_int⟩ hrat))
      · rw [hfbs_eq] at hkill
        exact False.elim (hno_pt (killedByBalls3_sound hg hu hAR hMw_c hcOrig_prim hq_ge1 hAc hq_eq
          ⟨hzb0, hc0b_int⟩ ⟨hzb1, hc1b_int⟩ ⟨hzb2, hc2b_int⟩
          (hballs_case ▸ hballs) hkill))
    · have hbad : ctx.maxQ + 1 ≤ ctx.minQ := by
        simpa only [nat_add_eq] using nat_ble_iff.mp hpruned
      omega
  · rw [hnhi, ite_true_eq] at hctx; cases hctx

/-! ### Section 5: Depth `2` (`d = 4 → 3`) Active Edges, Ellipsoid Loops, and `NodeD2Verified` -/

private lemma nodeD3_validGram_of_verified {nd : NodeD3} (hver : NodeD3Verified nd) :
    ValidGram 3 nd.B.toMat (gram3 nd.B).toMat nd.adj.toMat (nd.dG : ℤ) := by
  rcases hver with ⟨balls, subs, es, hfull⟩
  unfold checkD3FullNode at hfull
  extract_lets at hfull
  cases hgi : checkGramInv3 (gram3 nd.B) nd.adj nd.dG
  · rw [hgi, ite_neg_false] at hfull; cases hfull
  rcases checkGramInv3_spec hgi with ⟨hdG_ge1, hdetG, hGadj, hadjG, hadjSym⟩
  exact ⟨gram3_toMat nd.B, by omega, hdetG, hGadj, hadjG, hadjSym⟩

private lemma checkActiveEdge23_sound
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {B : Mat4x6} {dG : Nat} {adj : Mat4x4}
    (hg : ValidGram 4 B.toMat (gram4 B).toMat adj.toMat (dG : ℤ))
    {bm5 bmQ bzb vjMB : Mat4x6Cols} {wj : Fin 6 → Nat}
    (hcols : Col4Spec B.toMat adj.toMat bm5 bmQ bzb vjMB wj)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 4) ℤ}
    {R : Matrix (Fin 4) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {c : Fin 4 → ℤ} {qEdge : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qEdge) (hAc : A *ᵥ c = 0)
    (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qEdge : ℤ))
    (hmin : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qEdge : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    {co0 co1 co2 co3 pay : Nat}
    (hc0 : inZBSmall co0 = true ∧ zbToInt co0 = c 0)
    (hc1 : inZBSmall co1 = true ∧ zbToInt co1 = c 1)
    (hc2 : inZBSmall co2 = true ∧ zbToInt co2 = c 2)
    (hc3 : inZBSmall co3 = true ∧ zbToInt co3 = c 3)
    (hok : checkActiveEdge23 sixTorusD3MinTree dG bzb vjMB co0 co1 co2 co3 qEdge pay = true) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  unfold checkActiveEdge23 at hok
  replace hok := forceNat_elim hok; rcases hok with ⟨tidx, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨p1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨sigEnc, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨epsEnc, _, hok⟩
  rcases sixTorusD3MinTree_canon_idx tidx with ⟨idx, hidx_lt, hcanon⟩
  rw [hcanon] at hok
  let ndChild := sixTorusD3Tree.getD idx dfltNodeD3
  have hverChild : NodeD3Verified ndChild := hD3 idx hidx_lt
  have hgChild := nodeD3_validGram_of_verified hverChild
  have hmatch : checkNodeD3MinMatch ndChild (sixTorusD3MinTree.getD idx dfltD3Min) = true :=
    checkD3MinTreeRange_at 2046 0 idx sixTorus_d3MinTree_ok (Nat.zero_le _) (by omega)
  have hm_spec := checkNodeD3MinMatch_spec hmatch
  rcases hmin_eta : sixTorusD3MinTree.getD idx dfltD3Min with
    ⟨⟨tr0, tr1, tr2⟩, tMinMNum, tMinMDen, tDG⟩
  rw [hmin_eta] at hok hm_spec
  dsimp (config := { zeta := false }) only at hok hm_spec
  rcases hm_spec with ⟨hnum_eq, hden_eq, hdG_eq, htr0_s, htr1_s, htr2_s⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j0, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j2, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j3, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j4, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j5, _, hok⟩
  cases hguard : (Nat.ble 1 tMinMDen && Nat.beq tDG qEdge &&
      Nat.ble (Nat.mul tMinMNum dG) (Nat.mul qEdge tMinMDen) &&
      validPerm6 j0 j1 j2 j3 j4 j5)
  · rw [hguard, ite_neg_false] at hok; cases hok
  rw [hguard, ite_neg_true] at hok
  simp only [Bool.and_eq_true, nat_ble_iff, nat_beq_iff, nat_mul_eq] at hguard
  rcases hguard with ⟨⟨⟨_, htDG_eq⟩, hineq_edge⟩, hperm⟩
  rcases validPerm6_spec hperm with ⟨σ, hj0, hj1, hj2, hj3, hj4, hj5⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e0, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e2, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e3, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e4, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e5, _, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨p0, hp0_def, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨p1c, hp1_def, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨p2, hp2_def, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨p3, hp3_def, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨p4, hp4_def, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨p5, hp5_def, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨m0, _, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨m1, _, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨m2, _, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨m3, _, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨m4, _, hok⟩
  replace hok := forceCol4_elim hok; rcases hok with ⟨m5, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨base, _, hok⟩
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hr0_ok, hr1_ok⟩, hr2_ok⟩
  let ε : Fin 6 → ℤ := ![eSign e0, eSign e1, eSign e2, eSign e3, eSign e4, eSign e5]
  have hε : ∀ k : Fin 6, ε k = 1 ∨ ε k = -1 := by
    intro k; fin_cases k <;> exact eSign_one_or_neg_one _
  let P := signedPermMat σ ε
  let BP : Matrix (Fin 4) (Fin 6) ℤ := B.toMat * P
  have hbzb_col : ∀ k : Fin 6,
      Col4ZBSpec (bzb.col (σ k).val) (fun i ↦ B.toMat i (σ k)) := by
    intro k
    have hs := hcols (σ k)
    exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  have hp_spec : ∀ (k : Fin 6) (ek : Nat), ε k = eSign ek →
      Col4ZBSpec (negCol4ZB ek (bzb.col (σ k).val)) (fun i ↦ BP i k) := by
    intro k ek hek
    have h1 := negCol4ZB_spec ek (hbzb_col k)
    have hfn : (fun i ↦ B.toMat i (σ k) * eSign ek) = (fun i ↦ BP i k) := by
      ext i; dsimp [BP, P]; rw [mul_signedPermMat_apply, hek]
    rwa [hfn] at h1
  have hp0 : Col4ZBSpec p0 (fun i ↦ BP i 0) := hp0_def ▸ hj0 ▸ hp_spec 0 e0 rfl
  have hp1 : Col4ZBSpec p1c (fun i ↦ BP i 1) := hp1_def ▸ hj1 ▸ hp_spec 1 e1 rfl
  have hp2 : Col4ZBSpec p2 (fun i ↦ BP i 2) := hp2_def ▸ hj2 ▸ hp_spec 2 e2 rfl
  have hp3 : Col4ZBSpec p3 (fun i ↦ BP i 3) := hp3_def ▸ hj3 ▸ hp_spec 3 e3 rfl
  have hp4 : Col4ZBSpec p4 (fun i ↦ BP i 4) := hp4_def ▸ hj4 ▸ hp_spec 4 e4 rfl
  have hp5 : Col4ZBSpec p5 (fun i ↦ BP i 5) := hp5_def ▸ hj5 ▸ hp_spec 5 e5 rfl
  rcases checkRowU4_sound hc0 hc1 hc2 hc3 hp0 hp1 hp2 hp3 hp4 hp5 htr0_s hr0_ok with
    ⟨uRow0, hu0c, hu0B⟩
  rcases checkRowU4_sound hc0 hc1 hc2 hc3 hp0 hp1 hp2 hp3 hp4 hp5 htr1_s hr1_ok with
    ⟨uRow1, hu1c, hu1B⟩
  rcases checkRowU4_sound hc0 hc1 hc2 hc3 hp0 hp1 hp2 hp3 hp4 hp5 htr2_s hr2_ok with
    ⟨uRow2, hu2c, hu2B⟩
  let U' : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of ![uRow0, uRow1, uRow2]
  have hU'c : U' *ᵥ c = 0 := by
    ext r; fin_cases r
    · exact hu0c
    · exact hu1c
    · exact hu2c
  have hU'BP : U' * BP = ndChild.B.toMat := by
    ext r k; fin_cases r
    · simpa [U', Matrix.mul_apply] using hu0B k
    · simpa [U', Matrix.mul_apply] using hu1B k
    · simpa [U', Matrix.mul_apply] using hu2B k
  have hgram_eq : U' * (gram4 B).toMat * U'ᵀ = (gram3 ndChild.B).toMat := by
    have htr : (U' * BP)ᵀ = BPᵀ * U'ᵀ := Matrix.transpose_mul U' BP
    calc
      U' * (gram4 B).toMat * U'ᵀ
        = U' * (BP * BPᵀ) * U'ᵀ := by
            rw [hg.hG, ← gram_mul_signedPermMat B.toMat σ ε hε]
      _ = (U' * BP) * (BPᵀ * U'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (U' * BP) * (U' * BP)ᵀ := by rw [htr]
      _ = ndChild.B.toMat * ndChild.B.toMatᵀ := by rw [hU'BP]
      _ = (gram3 ndChild.B).toMat := hgChild.hG.symm
  have hdetU' : Matrix.det (U' * (gram4 B).toMat * U'ᵀ) = c ⬝ᵥ (adj.toMat *ᵥ c) := by
    rw [hgram_eq, hgChild.hdetG, hdG_eq, htDG_eq, hq_eq]
  rcases unimodular_factor_of_det_eq_quad_adj hc_prim (ne_of_gt hg.hdG_pos) hg.hdetG hg.hGadj
      hU'c (by omega) hdetU' with ⟨V', s₀, hU'V', _, hV'U'⟩
  let uChild := u * P
  let AChild := A * V'
  let RChild := U' * R
  have huChild : uChild = AChild * ndChild.B.toMat := by
    calc
      u * P = A * BP := by rw [hu, Matrix.mul_assoc]
      _ = ((A * V') * U') * BP := by rw [project_left_mul_eq hAc hV'U']
      _ = (A * V') * (U' * BP) := Matrix.mul_assoc _ _ _
      _ = AChild * ndChild.B.toMat := by rw [hU'BP]
  have hARChild : AChild * RChild = 1 := right_inv_project hAR hAc hV'U'
  have hindChild : ColsPairwiseIndepMod5 (intMatToZMod5 uChild) :=
    hind.mul_signedPermMat σ hε
  have hno_ptChild :
      ¬ ∃ x ∈ subtorusFromGenerators uChild, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) :=
    no_fifth_point_mul_signedPermMat σ ε hε hno_pt
  have hdG_ge1 : 1 ≤ dG := by
    have : (0 : ℤ) < (dG : ℤ) := hg.hdG_pos; omega
  have hminChild : ∀ c' : Fin 3 → ℤ, c' ≠ 0 → AChild *ᵥ c' = 0 →
      (3 * ndChild.dG * ndChild.minMNum : ℤ) ≤
        (4 * ndChild.minMDen : ℤ) * (c' ⬝ᵥ (ndChild.adj.toMat *ᵥ c')) := by
    intro c' hc'_nz hAVc'
    have hadjG' : ndChild.adj.toMat * (gram3 ndChild.B).toMat =
        (qEdge : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
      rw [hgChild.hadjG, hdG_eq, htDG_eq]
    have hkz := hg.kz_three_quarters_bound (q₁ := (qEdge : ℤ)) (by omega) hAc hq_eq hmin
      hU'c hU'V' hV'U' hgram_eq.symm hadjG' hc'_nz hAVc'
    have hbd := kz_child_minM_bound hdG_ge1 hineq_edge hkz
    rwa [← hnum_eq, ← hden_eq, ← htDG_eq, ← hdG_eq] at hbd
  have hchild_g2 :=
    sixTorus_d3_node_sound hverChild huChild hARChild hindChild hno_ptChild hminChild
  exact isSignedCoordPerm_trans
    (isSignedCoordPerm_subtorusFromGenerators_mul_signedPermMat u σ ε hε) hchild_g2

private lemma sos4Loop0_at (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4) (sh0 c1 c2 c3 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos4Loop0 d3Tree ctx mwZB ns rem0 fbs sh0 c1 c2 c3 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos4Loop0 d3Tree ctx mwZB ns rem0 fbs sh0 c1 c2 c3 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  rcases ctx with ⟨dG, minQ, maxQ, bm5, bmQ, bzb, vjMB, w0, w1, w2, w3, w4, w5, balls⟩
  rcases mwZB with ⟨mr0, mr1, mr2, mr3⟩
  dsimp only [sos4Loop0] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos4Loop1_at (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4) (sh1 c2 c3 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos4Loop1 d3Tree ctx mwZB ns rem0 fbs sh1 c2 c3 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos4Loop1 d3Tree ctx mwZB ns rem0 fbs sh1 c2 c3 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos4Loop1] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos4Loop2_at (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4) (sh2 c3 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos4Loop2 d3Tree ctx mwZB ns rem0 fbs sh2 c3 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos4Loop2 d3Tree ctx mwZB ns rem0 fbs sh2 c3 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos4Loop2] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos4Loop3_at (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos4Loop3 d3Tree ctx mwZB ns rem0 fbs cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos4Loop3 d3Tree ctx mwZB ns rem0 fbs 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos4Loop3] at hok ⊢
  rcases if_neg_forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma runD2LinesLoop_uncons (d3Tree : BTree NodeD3Min) (adj2 : Mat4x4) (ctx : CtxD2)
    (w0 : Nat × Nat × Nat × Nat) (ws : List (Nat × Nat × Nat × Nat))
    (Mw0 : Mat4x4) (sos0 : SOS4) (ss : List (Mat4x4 × SOS4))
    (es esOut : List Nat)
    (hok : runD2LinesLoop d3Tree adj2 ctx (w0 :: ws) ((Mw0, sos0) :: ss) es = .ok esOut) :
    ∃ (mwZB : Mat4x4ZB) (ns : NatSOS4)
      (fbs : List FastBall4) (rem0 rad3 cnt3 : Nat) (es' : List Nat),
      checkSublat4 w0 Mw0 = true ∧
      checkSOS4 (quadAdj4 Mw0 adj2) sos0 = true ∧
      mat4ToZB Mw0 = some mwZB ∧
      toNatSOS4 sos0 = some ns ∧
      rem0 = Nat.mul ns.S ctx.maxQ ∧
      isqrtChecked (Nat.div rem0 ns.a3) = some rad3 ∧
      Nat.add (Nat.div rad3 ns.l33) 1 = cnt3 ∧
      fbs = (ctx.balls.map fun b =>
        let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
        let c0 := Vec4.mk Mw0.r0.a0 Mw0.r1.a0 Mw0.r2.a0 Mw0.r3.a0
        let c1 := Vec4.mk Mw0.r0.a1 Mw0.r1.a1 Mw0.r2.a1 Mw0.r3.a1
        let c2 := Vec4.mk Mw0.r0.a2 Mw0.r1.a2 Mw0.r2.a2 Mw0.r3.a2
        let c3 := Vec4.mk Mw0.r0.a3 Mw0.r1.a3 Mw0.r2.a3 Mw0.r3.a3
        FastBall4.mk
          (intModNat (dot4 c0 thV) 1024) (intModNat (dot4 c1 thV) 1024)
          (intModNat (dot4 c2 thV) 1024) (intModNat (dot4 c3 thV) 1024)
          (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) (1048576 * (ctx.dG * b.rden))) ∧
      sos4Loop3 d3Tree ctx mwZB ns rem0 fbs cnt3 ZB es = .ok es' ∧
      runD2LinesLoop d3Tree adj2 ctx ws ss es' = .ok esOut := by
  rw [runD2LinesLoop.eq_2] at hok
  rcases if_neg_stepL_ok hok with ⟨hsub, hok⟩
  rcases if_neg_stepL_ok hok with ⟨hsos, hok⟩
  cases hmw : mat4ToZB Mw0 <;> rw [hmw] at hok
  · cases hok
  rename_i mwZB
  cases hns : toNatSOS4 sos0 <;> rw [hns] at hok
  · cases hok
  rename_i ns
  dsimp (config := { zeta := false }) only at hok
  rcases if_neg_stepL_ok hok with ⟨_, hok⟩
  dsimp only at hok
  cases hsq : isqrtChecked (Nat.div (Nat.mul ns.S ctx.maxQ) ns.a3) <;> rw [hsq] at hok
  · cases hok
  rename_i rad3
  dsimp (config := { zeta := false }) only at hok
  rcases forceNat_stepL hok with ⟨cnt3, hcnt3, hok⟩
  cases hloop : sos4Loop3 d3Tree ctx mwZB ns (Nat.mul ns.S ctx.maxQ)
      (ctx.balls.map fun b =>
        let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
        let c0 := Vec4.mk Mw0.r0.a0 Mw0.r1.a0 Mw0.r2.a0 Mw0.r3.a0
        let c1 := Vec4.mk Mw0.r0.a1 Mw0.r1.a1 Mw0.r2.a1 Mw0.r3.a1
        let c2 := Vec4.mk Mw0.r0.a2 Mw0.r1.a2 Mw0.r2.a2 Mw0.r3.a2
        let c3 := Vec4.mk Mw0.r0.a3 Mw0.r1.a3 Mw0.r2.a3 Mw0.r3.a3
        FastBall4.mk
          (intModNat (dot4 c0 thV) 1024) (intModNat (dot4 c1 thV) 1024)
          (intModNat (dot4 c2 thV) 1024) (intModNat (dot4 c3 thV) 1024)
          (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) (1048576 * (ctx.dG * b.rden)))
      cnt3 ZB es <;> rw [hloop] at hok
  · cases hok
  rename_i es'
  dsimp (config := { zeta := false }) only at hok
  exact ⟨mwZB, ns, _, _, rad3, cnt3, es',
    hsub, hsos, rfl, rfl, rfl, hsq, hcnt3, rfl, hloop, hok⟩

private lemma runD2LinesLoop_mem (d3Tree : BTree NodeD3Min) (adj2 : Mat4x4) (ctx : CtxD2) :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (subs : List (Mat4x4 × SOS4))
      (es esOut : List Nat) (w : Nat × Nat × Nat × Nat),
      runD2LinesLoop d3Tree adj2 ctx ws subs es = .ok esOut →
      w ∈ ws →
      ∃ (Mw : Mat4x4) (sos : SOS4) (mwZB : Mat4x4ZB) (ns : NatSOS4)
        (fbs : List FastBall4) (rem0 rad3 cnt3 : Nat) (esIn es3Out : List Nat),
        checkSublat4 w Mw = true ∧
        checkSOS4 (quadAdj4 Mw adj2) sos = true ∧
        mat4ToZB Mw = some mwZB ∧
        toNatSOS4 sos = some ns ∧
        rem0 = Nat.mul ns.S ctx.maxQ ∧
        isqrtChecked (Nat.div rem0 ns.a3) = some rad3 ∧
        Nat.add (Nat.div rad3 ns.l33) 1 = cnt3 ∧
        fbs = (ctx.balls.map fun b =>
          let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
          let c0 := Vec4.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0 Mw.r3.a0
          let c1 := Vec4.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1 Mw.r3.a1
          let c2 := Vec4.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2 Mw.r3.a2
          let c3 := Vec4.mk Mw.r0.a3 Mw.r1.a3 Mw.r2.a3 Mw.r3.a3
          FastBall4.mk
            (intModNat (dot4 c0 thV) 1024) (intModNat (dot4 c1 thV) 1024)
            (intModNat (dot4 c2 thV) 1024) (intModNat (dot4 c3 thV) 1024)
            (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) (1048576 * (ctx.dG * b.rden))) ∧
        sos4Loop3 d3Tree ctx mwZB ns rem0 fbs cnt3 ZB esIn = .ok es3Out
  | [], _, _, _, _, _, hw => by cases hw
  | _ :: _, [], _, _, _, hok, _ => by cases hok
  | w0 :: ws, (Mw0, sos0) :: ss, es, esOut, w, hok, hw => by
    rcases runD2LinesLoop_uncons d3Tree adj2 ctx w0 ws Mw0 sos0 ss es esOut hok with
      ⟨mwZB, ns, fbs, rem0, rad3, cnt3, es',
       hsub, hsos, hmw, hns, hrem0, hsq, hcnt3, hfbs, hloop, hrest_ok⟩
    rcases List.mem_cons.mp hw with rfl | hrest
    · exact ⟨Mw0, sos0, mwZB, ns, fbs, rem0, rad3, cnt3, es, es',
        hsub, hsos, hmw, hns, hrem0, hsq, hcnt3, hfbs, hloop⟩
    · exact runD2LinesLoop_mem d3Tree adj2 ctx ws ss es' esOut w hrest_ok hrest

private lemma d2_maxQ_bound {B : Mat4x6} {dG : Nat} {adj : Mat4x4} {b0 : Ball4}
    (hg : ValidGram 4 B.toMat (gram4 B).toMat adj.toMat (dG : ℤ))
    (hb0 : checkBall4 B dG adj b0 = true)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 4) ℤ}
    {R : Matrix (Fin 4) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {c : Fin 4 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hmin : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    (hnum : 1 ≤ dG * 7 * b0.rden) (hden : 1 ≤ 12 * b0.rnum) :
    qNat ≤ (dG * 7 * b0.rden - 1) / (12 * b0.rnum) := by
  by_contra hgt
  push Not at hgt
  have hmul := mul_le_of_div_pred_lt hnum hden hgt
  rcases checkBall4_sound hg hb0 with ⟨_, hrden, hb_cols⟩
  let θ : Fin 4 → ℝ :=
    ![(b0.th0 : ℝ) / 1024, (b0.th1 : ℝ) / 1024, (b0.th2 : ℝ) / 1024, (b0.th3 : ℝ) / 1024]
  rcases hg.exists_approx_d4 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq hmin θ with
    ⟨φ, z, _, hη_bd⟩
  apply hno_pt
  apply exists_fifth_point_of_col_bounds hu θ φ z
  apply hb_cols
  have hhalf : distInt (vecIntToReal c ⬝ᵥ θ) ≤ 1 / 2 := distInt_le_half _
  have hnn : 0 ≤ distInt (vecIntToReal c ⬝ᵥ θ) := by
    rcases exists_abs_sub_int_eq_distInt (vecIntToReal c ⬝ᵥ θ) with ⟨k, hk⟩
    rw [← hk]; exact abs_nonneg _
  have hsq : (distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 + 1 / 3 ≤ 7 / 12 := by nlinarith
  have hdGR_nn : (0 : ℝ) ≤ (dG : ℝ) / (qNat : ℝ) := by positivity
  have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
  have hrdenR : (0 : ℝ) < (b0.rden : ℝ) := by exact_mod_cast hrden
  have hmulR : (dG : ℝ) * 7 * (b0.rden : ℝ) ≤ (qNat : ℝ) * (12 * (b0.rnum : ℝ)) := by
    exact_mod_cast hmul
  have hcap : (7 / 12) * ((dG : ℝ) / (qNat : ℝ)) ≤ (b0.rnum : ℝ) / (b0.rden : ℝ) := by
    rw [le_div_iff₀ hrdenR]
    have hpos_f : (0 : ℝ) < 12 * (qNat : ℝ) := by positivity
    apply le_of_mul_le_mul_right _ hpos_f
    have h1 : (7 / 12) * ((dG : ℝ) / (qNat : ℝ)) * (b0.rden : ℝ) * (12 * (qNat : ℝ)) =
        (dG : ℝ) * 7 * (b0.rden : ℝ) := by
      field_simp [ne_of_gt hqR]
    linarith
  calc
    _ ≤ ((distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 + 1 / 3) * ((dG : ℝ) / (qNat : ℝ)) := by
          simpa using hη_bd
    _ ≤ (7 / 12) * ((dG : ℝ) / (qNat : ℝ)) := mul_le_mul_of_nonneg_right hsq hdGR_nn
    _ ≤ (b0.rnum : ℝ) / (b0.rden : ℝ) := hcap

private lemma checkD2NodeMeta_eqWs {eqW : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) → Bool}
    (heqW : ∀ a b, eqW a b = true → a = b) :
    ∀ (xs ys : List (Nat × Nat × Nat × Nat)),
      checkD2NodeMeta.eqWs eqW xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, hf => by cases hf
  | _ :: _, [], hf => by cases hf
  | a :: xs, b :: ys, hf => by
    simp only [checkD2NodeMeta.eqWs, Bool.and_eq_true] at hf
    rw [heqW a b hf.1, checkD2NodeMeta_eqWs heqW xs ys hf.2]

private lemma sixTorus_d2_line_sound
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {nd : NodeD2}
    (hg : ValidGram 4 nd.B.toMat (gram4 nd.B).toMat nd.adj.toMat (nd.dG : ℤ))
    {b0 : Ball4} {bsRest : List Ball4}
    (hballs : ∀ b ∈ (b0 :: bsRest), checkBall4 nd.B nd.dG nd.adj b = true)
    {bm5 bmQ bzb vjMB : Mat4x6Cols} {w0 w1 w2 w3 w4 w5 : Nat}
    (hcols : Col4Spec nd.B.toMat nd.adj.toMat bm5 bmQ bzb vjMB ![w0, w1, w2, w3, w4, w5])
    {ctx : CtxD2}
    (hctx_eq : CtxD2.mk nd.dG ctx.minQ ctx.maxQ bm5 bmQ bzb vjMB w0 w1 w2 w3 w4 w5
      (b0 :: bsRest) = ctx)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 4) ℤ}
    {R : Matrix (Fin 4) (Fin 2) ℤ} (hu : u = A * nd.B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {cOrig₀ : Fin 4 → ℤ} {qNat : Nat}
    (hq_ge1 : 1 ≤ qNat) (hcOrig₀_prim : IsPrimitiveIntVec cOrig₀)
    (hAc₀ : A *ᵥ cOrig₀ = 0) (hq₀_eq : cOrig₀ ⬝ᵥ (nd.adj.toMat *ᵥ cOrig₀) = (qNat : ℤ))
    (hmin₀ : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (nd.adj.toMat *ᵥ c'))
    (hminQ_le : ctx.minQ ≤ qNat) (hmaxQ_ge : qNat ≤ ctx.maxQ)
    {w : Nat × Nat × Nat × Nat} {z₀ : Fin 4 → ℤ}
    (hz₀ : (lineBasis4 w).toMat *ᵥ z₀ = cOrig₀)
    {ws : List (Nat × Nat × Nat × Nat)} {subs : List (Mat4x4 × SOS4)}
    {es esFinal : List Nat}
    (hw_mem : w ∈ ws)
    (hrun : runD2LinesLoop sixTorusD3MinTree nd.adj ctx ws subs es = .ok esFinal) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  rcases runD2LinesLoop_mem sixTorusD3MinTree nd.adj ctx ws subs es esFinal w hrun hw_mem with
    ⟨Mw, sos, mwZB, ns, fbs, rem0, rad3, cnt3, esIn, es3Out,
     hsub, hsos, hmw, hns, hrem0_def, hsq3, hcnt3_def, hfbs_def, hloop3⟩
  clear hrun
  rcases checkSublat4_sound hsub hcOrig₀_prim hz₀ with ⟨cSub₀, hcSub₀_prim, hMw₀⟩
  have hex_norm : ∃ cSub cOrig : Fin 4 → ℤ,
      LexPos4 cSub ∧ IsPrimitiveIntVec cSub ∧ IsPrimitiveIntVec cOrig ∧
      Mw.toMat *ᵥ cSub = cOrig ∧ A *ᵥ cOrig = 0 ∧
      cOrig ⬝ᵥ (nd.adj.toMat *ᵥ cOrig) = (qNat : ℤ) := by
    rcases lexPos4_or_neg hcSub₀_prim.1 with hpos | hneg
    · exact ⟨cSub₀, cOrig₀, hpos, hcSub₀_prim, hcOrig₀_prim, hMw₀, hAc₀, hq₀_eq⟩
    · refine ⟨-cSub₀, -cOrig₀, hneg, isPrimitiveIntVec_neg hcSub₀_prim,
        isPrimitiveIntVec_neg hcOrig₀_prim,
        by rw [Matrix.mulVec_neg, hMw₀],
        by rw [Matrix.mulVec_neg, hAc₀, neg_zero], ?_⟩
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hq₀_eq]
  rcases hex_norm with ⟨cSub, cOrig, hlex, hcSub_prim, hcOrig_prim, hMw_c, hAc, hq_eq⟩
  rcases checkSOS4_spec hsos with ⟨_, halpha_ge1, hLdiag, hLtri, hsos_id⟩
  rcases toNatSOS4_eq_some hLdiag hns with
    ⟨hS_eq, ha0_eq, ha1_eq, ha2_eq, ha3_eq,
     hl00_s, hl11_s, hl22_s, hl33_s,
     hl01_s, hl02_s, hl03_s, hl12_s, hl13_s, hl23_s⟩
  have hadjW_eval : cSub ⬝ᵥ ((quadAdj4 Mw nd.adj).toMat *ᵥ cSub) = (qNat : ℤ) := by
    rw [quadAdj4_toMat, quad_congr_eval, hMw_c, hq_eq]
  let L0 : ℤ := (ns.l00 : ℤ) * cSub 0 +
    (zbToInt ns.l01 * cSub 1 + zbToInt ns.l02 * cSub 2 + zbToInt ns.l03 * cSub 3)
  let L1 : ℤ := (ns.l11 : ℤ) * cSub 1 +
    (zbToInt ns.l12 * cSub 2 + zbToInt ns.l13 * cSub 3)
  let L2 : ℤ := (ns.l22 : ℤ) * cSub 2 + zbToInt ns.l23 * cSub 3
  let L3 : ℤ := (ns.l33 : ℤ) * cSub 3
  let T0 : ℕ := ns.a0 * (L0.natAbs * L0.natAbs)
  let T1 : ℕ := ns.a1 * (L1.natAbs * L1.natAbs)
  let T2 : ℕ := ns.a2 * (L2.natAbs * L2.natAbs)
  let T3 : ℕ := ns.a3 * (L3.natAbs * L3.natAbs)
  have hSOS_nat : T0 + T1 + T2 + T3 = ns.S * qNat := by
    have hid := hsos_id cSub
    rw [hadjW_eval, Fin.sum_univ_four] at hid
    have hr0 : (sos.L.toMat 0) ⬝ᵥ cSub = L0 := by
      simp [L0, dotProduct, Fin.sum_univ_four,
        ← hl00_s.2.2, ← hl01_s.2, ← hl02_s.2, ← hl03_s.2]; ring
    have hr1 : (sos.L.toMat 1) ⬝ᵥ cSub = L1 := by
      have h10 := hLtri 1 0 (by decide)
      simp [L1, dotProduct, Fin.sum_univ_four, h10,
        ← hl11_s.2.2, ← hl12_s.2, ← hl13_s.2]; ring
    have hr2 : (sos.L.toMat 2) ⬝ᵥ cSub = L2 := by
      have h20 := hLtri 2 0 (by decide); have h21 := hLtri 2 1 (by decide)
      simp [L2, dotProduct, Fin.sum_univ_four, h20, h21, ← hl22_s.2.2, ← hl23_s.2]
    have hr3 : (sos.L.toMat 3) ⬝ᵥ cSub = L3 := by
      have h30 := hLtri 3 0 (by decide); have h31 := hLtri 3 1 (by decide)
      have h32 := hLtri 3 2 (by decide)
      simp [L3, dotProduct, Fin.sum_univ_four, h30, h31, h32, ← hl33_s.2.2]
    rw [hr0, hr1, hr2, hr3] at hid
    dsimp [SOS4.alpha] at hid
    rw [← hS_eq, ← ha0_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq] at hid
    have hsqZ : ∀ (a : ℕ) (L : ℤ), (a : ℤ) * L ^ 2 = ((a * (L.natAbs * L.natAbs) : ℕ) : ℤ) := by
      intro a L; push_cast; rw [← sq, sq_abs]
    rw [hsqZ, hsqZ, hsqZ, hsqZ] at hid
    exact_mod_cast hid.symm
  have hSq_le_rem0 : ns.S * qNat ≤ rem0 := by
    rw [hrem0_def, nat_mul_eq]; exact Nat.mul_le_mul_left ns.S hmaxQ_ge
  have ha3_ge1 : 1 ≤ ns.a3 := by rw [ha3_eq]; simpa [SOS4.alpha] using halpha_ge1 3
  have ha2_ge1 : 1 ≤ ns.a2 := by rw [ha2_eq]; simpa [SOS4.alpha] using halpha_ge1 2
  have ha1_ge1 : 1 ≤ ns.a1 := by rw [ha1_eq]; simpa [SOS4.alpha] using halpha_ge1 1
  have ha0_ge1 : 1 ≤ ns.a0 := by rw [ha0_eq]; simpa [SOS4.alpha] using halpha_ge1 0
  -- Step `c3` (`sos4Loop3`):
  have hL3_abs : |L3| ≤ (rad3 : ℤ) :=
    abs_le_of_mul_sq_le_isqrt ha3_ge1 (by omega : T3 ≤ rem0) hsq3
  rcases outer_coord_in_range hl33_s.1 hlex.1 hL3_abs with ⟨c3b, hc3b_int, hc3b_lo, hc3b_hi⟩
  have hc3_cnt : c3b < ZB + cnt3 := by
    rw [← hcnt3_def]; simpa only [nat_add_eq, nat_div_eq] using hc3b_hi
  rcases sos4Loop3_at sixTorusD3MinTree ctx mwZB ns rem0 fbs cnt3 ZB c3b
      esIn es3Out hloop3 hc3b_lo hc3_cnt with ⟨es3In, es3Mid, hstep3⟩
  clear hloop3
  unfold sos4Loop3 at hstep3
  cases hzb3 : inZBSmall c3b
  · rw [hzb3, ite_neg_false] at hstep3; cases hstep3
  rw [hzb3, ite_neg_true] at hstep3
  extract_lets lva3 hz3 at hstep3
  replace hstep3 := forceNat_stepL hstep3; rcases hstep3 with ⟨term3, hterm3_def, hstep3⟩
  extract_lets res3 at hstep3
  cases hres3 : res3 <;> rw [hres3] at hstep3
  · cases hstep3
  rename_i es3Res
  clear hstep3
  dsimp (config := { zeta := false }) only [res3] at hres3
  have hterm3_eq : term3 = T3 := by
    rw [← hterm3_def]
    dsimp only [lva3, T3]
    rw [nat_mul_eq, nat_mul_eq, nat_mul_eq, biasAbs_eq_natAbs hc3b_int]
    have hL3_nat : L3.natAbs = (cSub 3).natAbs * ns.l33 := by
      dsimp [L3]; rw [Int.natAbs_mul, Int.natAbs_natCast]; ring
    rw [hL3_nat]
  subst hterm3_eq
  rw [nat_ble_iff.mpr (by omega : T3 ≤ rem0), ite_true_eq] at hres3
  replace hres3 := forceNat_stepL hres3; rcases hres3 with ⟨rem2, hrem2_def, hres3⟩
  have hrem2_eq : rem2 = rem0 - T3 := by rw [← hrem2_def, nat_sub_eq]
  cases hsq2 : isqrtChecked (Nat.div rem2 ns.a2) <;> rw [hsq2] at hres3
  · cases hres3
  rename_i rad2
  dsimp (config := { zeta := false }) only at hres3
  replace hres3 := forceNat_stepL hres3; rcases hres3 with ⟨sh2, hsh2_def, hres3⟩
  cases hsb2 : sosBoundsOpt rad2 ns.l22 sh2 hz3 <;> rw [hsb2] at hres3
  · cases hres3
  rename_i bnd2
  rcases bnd2 with ⟨cnt2, lo2⟩
  dsimp (config := { zeta := false }) only at hres3
  -- Step `c2` (`sos4Loop2`):
  have hsh2_eq : zbToInt sh2 = zbToInt ns.l23 * cSub 3 := by
    rw [← hsh2_def]
    rcases biasMulAdd_spec ZB ns.l23 c3b (by simp) (inZBSmall_spec hl23_s.1)
      (inZBSmall_spec hzb3) with ⟨he, _⟩
    rw [he, zbToInt_ZB, zero_add, hl23_s.2, hc3b_int]
  have hL2_abs : |L2| ≤ (rad2 : ℤ) :=
    abs_le_of_mul_sq_le_isqrt ha2_ge1 (by omega : T2 ≤ rem2) hsq2
  have hhz3_imp : hz3 = true → 0 ≤ cSub 2 := by
    intro hh
    have hc30 : cSub 3 = 0 := by rw [← hc3b_int, nat_beq_iff.mp hh, zbToInt_ZB]
    exact hlex.2.1 hc30
  rcases (sosBoundsOpt_eq_some hsb2).2.2.2.2 (cSub 2) (by dsimp [L2] at hL2_abs; rwa [hsh2_eq])
      hhz3_imp with ⟨c2b, hc2b_int, hzb2, hc2b_lo, hc2b_hi⟩
  rcases sos4Loop2_at sixTorusD3MinTree ctx mwZB ns rem0 fbs sh2 c3b rem2 hz3 cnt2 lo2 c2b
      es3In es3Res hres3 hc2b_lo hc2b_hi with ⟨es2In, es2Mid, hstep2⟩
  clear hres3
  unfold sos4Loop2 at hstep2
  extract_lets lv_b2 lva2 hz2 at hstep2
  replace hstep2 := forceNat_stepL hstep2; rcases hstep2 with ⟨term2, hterm2_def, hstep2⟩
  extract_lets res2 at hstep2
  cases hres2 : res2 <;> rw [hres2] at hstep2
  · cases hstep2
  rename_i es2Res
  clear hstep2
  dsimp (config := { zeta := false }) only [res2] at hres2
  have hsh2_shift : inZBShift sh2 = true := (sosBoundsOpt_eq_some hsb2).2.2.1
  have hterm2_eq : term2 = T2 := by
    rw [← hterm2_def]
    dsimp only [lva2, lv_b2]
    have habs2 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l22 c2b) sh2) (Nat.mul ZB ns.l22)) =
        L2.natAbs := by
      have hZ := biasLinear_abs_spec hl22_s.2.1 hzb2 hsh2_shift
      rw [hc2b_int, hsh2_eq, ← Int.natCast_natAbs L2] at hZ
      exact_mod_cast hZ
    rw [habs2, nat_mul_eq, nat_mul_eq]
  subst hterm2_eq
  rw [nat_ble_iff.mpr (by omega : T2 ≤ rem2), ite_true_eq] at hres2
  replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨rem1, hrem1_def, hres2⟩
  have hrem1_eq : rem1 = rem2 - T2 := by rw [← hrem1_def, nat_sub_eq]
  cases hsq1 : isqrtChecked (Nat.div rem1 ns.a1) <;> rw [hsq1] at hres2
  · cases hres2
  rename_i rad1
  dsimp (config := { zeta := false }) only at hres2
  replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨s1_1, hs1_1_def, hres2⟩
  replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨sh1, hsh1_def, hres2⟩
  cases hsb1 : sosBoundsOpt rad1 ns.l11 sh1 hz2 <;> rw [hsb1] at hres2
  · cases hres2
  rename_i bnd1
  rcases bnd1 with ⟨cnt1, lo1⟩
  dsimp (config := { zeta := false }) only at hres2
  -- Step `c1` (`sos4Loop1`):
  have hsh1_eq : zbToInt sh1 = zbToInt ns.l12 * cSub 2 + zbToInt ns.l13 * cSub 3 := by
    rw [← hsh1_def, ← hs1_1_def]
    rcases biasMulAdd_spec ZB ns.l12 c2b (by simp) (inZBSmall_spec hl12_s.1)
      (inZBSmall_spec hzb2) with ⟨he1, hb1⟩
    simp only [zbToInt_ZB, abs_zero, zero_add] at he1 hb1
    rcases biasMulAdd_spec (biasMulAdd ZB ns.l12 c2b) ns.l13 c3b (by omega)
      (inZBSmall_spec hl13_s.1) (inZBSmall_spec hzb3) with ⟨he2, _⟩
    rw [he2, he1, hl12_s.2, hl13_s.2, hc2b_int, hc3b_int]
  have hL1_abs : |L1| ≤ (rad1 : ℤ) :=
    abs_le_of_mul_sq_le_isqrt ha1_ge1 (by omega : T1 ≤ rem1) hsq1
  have hhz2_imp : hz2 = true → 0 ≤ cSub 1 := by
    intro hh
    dsimp [hz2, hz3] at hh
    rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at hh
    have hc30 : cSub 3 = 0 := by rw [← hc3b_int, hh.1, zbToInt_ZB]
    have hc20 : cSub 2 = 0 := by rw [← hc2b_int, hh.2, zbToInt_ZB]
    exact hlex.2.2.1 ⟨hc30, hc20⟩
  rcases (sosBoundsOpt_eq_some hsb1).2.2.2.2 (cSub 1) (by dsimp [L1] at hL1_abs; rwa [hsh1_eq])
      hhz2_imp with ⟨c1b, hc1b_int, hzb1, hc1b_lo, hc1b_hi⟩
  rcases sos4Loop1_at sixTorusD3MinTree ctx mwZB ns rem0 fbs sh1 c2b c3b rem1 hz2 cnt1 lo1 c1b
      es2In es2Res hres2 hc1b_lo hc1b_hi with ⟨es1In, es1Mid, hstep1⟩
  clear hres2
  unfold sos4Loop1 at hstep1
  extract_lets lv_b1 lva1 hz1 at hstep1
  replace hstep1 := forceNat_stepL hstep1; rcases hstep1 with ⟨term1, hterm1_def, hstep1⟩
  extract_lets res1 at hstep1
  cases hres1 : res1 <;> rw [hres1] at hstep1
  · cases hstep1
  rename_i es1Res
  clear hstep1
  dsimp (config := { zeta := false }) only [res1] at hres1
  have hsh1_shift : inZBShift sh1 = true := (sosBoundsOpt_eq_some hsb1).2.2.1
  have hterm1_eq : term1 = T1 := by
    rw [← hterm1_def]
    dsimp only [lva1, lv_b1]
    have habs1 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l11 c1b) sh1) (Nat.mul ZB ns.l11)) =
        L1.natAbs := by
      have hZ := biasLinear_abs_spec hl11_s.2.1 hzb1 hsh1_shift
      rw [hc1b_int, hsh1_eq, ← Int.natCast_natAbs L1] at hZ
      exact_mod_cast hZ
    rw [habs1, nat_mul_eq, nat_mul_eq]
  subst hterm1_eq
  rw [nat_ble_iff.mpr (by omega : T1 ≤ rem1), ite_true_eq] at hres1
  replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨rem_last, hrem_last_def, hres1⟩
  have hrem_last_eq : rem_last = rem1 - T1 := by rw [← hrem_last_def, nat_sub_eq]
  cases hsq0 : isqrtChecked (Nat.div rem_last ns.a0) <;> rw [hsq0] at hres1
  · cases hres1
  rename_i rad0
  dsimp (config := { zeta := false }) only at hres1
  replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨s0_1, hs0_1_def, hres1⟩
  replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨s0_2, hs0_2_def, hres1⟩
  replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨sh0, hsh0_def, hres1⟩
  cases hsb0 : sosBoundsOpt rad0 ns.l00 sh0 hz1 <;> rw [hsb0] at hres1
  · cases hres1
  rename_i bnd0
  rcases bnd0 with ⟨cnt0, lo0⟩
  dsimp (config := { zeta := false }) only at hres1
  -- Step `c0` (`sos4Loop0`):
  have hsh0_eq : zbToInt sh0 =
      zbToInt ns.l01 * cSub 1 + zbToInt ns.l02 * cSub 2 + zbToInt ns.l03 * cSub 3 := by
    rw [← hsh0_def, ← hs0_2_def, ← hs0_1_def]
    rcases biasMulAdd_spec ZB ns.l01 c1b (by simp) (inZBSmall_spec hl01_s.1)
      (inZBSmall_spec hzb1) with ⟨he1, hb1⟩
    simp only [zbToInt_ZB, abs_zero, zero_add] at he1 hb1
    rcases biasMulAdd_spec (biasMulAdd ZB ns.l01 c1b) ns.l02 c2b (by omega)
      (inZBSmall_spec hl02_s.1) (inZBSmall_spec hzb2) with ⟨he2, hb2⟩
    rcases biasMulAdd_spec (biasMulAdd (biasMulAdd ZB ns.l01 c1b) ns.l02 c2b) ns.l03 c3b
      (by omega) (inZBSmall_spec hl03_s.1) (inZBSmall_spec hzb3) with ⟨he3, _⟩
    rw [he3, he2, he1, hl01_s.2, hl02_s.2, hl03_s.2, hc1b_int, hc2b_int, hc3b_int]
  have hL0_abs : |L0| ≤ (rad0 : ℤ) :=
    abs_le_of_mul_sq_le_isqrt ha0_ge1 (by omega : T0 ≤ rem_last) hsq0
  have hhz1_pos : hz1 = true → 0 < cSub 0 := by
    intro hh
    dsimp [hz1, hz2, hz3] at hh
    simp only [Bool.and_eq_true, nat_beq_iff] at hh
    have hc30 : cSub 3 = 0 := by rw [← hc3b_int, hh.1.1, zbToInt_ZB]
    have hc20 : cSub 2 = 0 := by rw [← hc2b_int, hh.1.2, zbToInt_ZB]
    have hc10 : cSub 1 = 0 := by rw [← hc1b_int, hh.2, zbToInt_ZB]
    exact hlex.2.2.2 ⟨hc30, hc20, hc10⟩
  rcases (sosBoundsOpt_eq_some hsb0).2.2.2.2 (cSub 0) (by dsimp [L0] at hL0_abs; rwa [hsh0_eq])
      (fun hh ↦ le_of_lt (hhz1_pos hh)) with ⟨c0b, hc0b_int, hzb0, hc0b_lo, hc0b_hi⟩
  rcases sos4Loop0_at sixTorusD3MinTree ctx mwZB ns rem0 fbs sh0 c1b c2b c3b rem_last hz1
      cnt0 lo0 c0b es1In es1Res hres1 hc0b_lo hc0b_hi with ⟨es0In, es0Mid, hstep0⟩
  clear hres1
  have hctx_eta : ctx = ⟨nd.dG, ctx.minQ, ctx.maxQ, bm5, bmQ, bzb, vjMB,
      w0, w1, w2, w3, w4, w5, b0 :: bsRest⟩ := hctx_eq.symm
  have hctx_balls_dG : ctx.balls = b0 :: bsRest ∧ ctx.dG = nd.dG := by
    rw [← hctx_eq]; exact ⟨rfl, rfl⟩
  have hfbs_eq : fbs = ((b0 :: bsRest).map fun b =>
      let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
      let c0 := Vec4.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0 Mw.r3.a0
      let c1 := Vec4.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1 Mw.r3.a1
      let c2 := Vec4.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2 Mw.r3.a2
      let c3 := Vec4.mk Mw.r0.a3 Mw.r1.a3 Mw.r2.a3 Mw.r3.a3
      FastBall4.mk
        (intModNat (dot4 c0 thV) 1024) (intModNat (dot4 c1 thV) 1024)
        (intModNat (dot4 c2 thV) 1024) (intModNat (dot4 c3 thV) 1024)
        (1048576 * (3 * b.rnum)) (3 * nd.dG * b.rden) (1048576 * (nd.dG * b.rden))) := by
    rw [hfbs_def, hctx_balls_dG.1, hctx_balls_dG.2]
  rw [hctx_eta] at hstep0
  rcases hmw_eta : mwZB with ⟨mr0, mr1, mr2, mr3⟩
  rw [hmw_eta] at hstep0
  unfold sos4Loop0 at hstep0
  dsimp (config := { zeta := false }) only at hstep0
  extract_lets lv_b0 lva0 at hstep0
  replace hstep0 := forceNat_stepL hstep0; rcases hstep0 with ⟨term0, hterm0_def, hstep0⟩
  extract_lets _ res0 at hstep0
  cases hres0 : res0 <;> rw [hres0] at hstep0
  · cases hstep0
  rename_i es0Res
  clear hstep0
  dsimp (config := { zeta := false }) only [res0] at hres0
  have hsh0_shift : inZBShift sh0 = true := (sosBoundsOpt_eq_some hsb0).2.2.1
  have hterm0_eq : term0 = T0 := by
    rw [← hterm0_def]
    dsimp only [lva0, lv_b0]
    have habs0 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)) =
        L0.natAbs := by
      have hZ := biasLinear_abs_spec hl00_s.2.1 hzb0 hsh0_shift
      rw [hc0b_int, hsh0_eq, ← Int.natCast_natAbs L0] at hZ
      exact_mod_cast hZ
    rw [habs0, nat_mul_eq, nat_mul_eq]
  subst hterm0_eq
  rw [nat_ble_iff.mpr (by omega : T0 ≤ rem_last), ite_true_eq] at hres0
  have hnot_zero : (hz1 && Nat.beq c0b ZB) = false := by
    by_contra htr
    have ht := Bool.eq_true_of_not_eq_false htr
    rw [Bool.and_eq_true, nat_beq_iff] at ht
    have hpos := hhz1_pos ht.1
    rw [← hc0b_int, ht.2, zbToInt_ZB] at hpos; omega
  rw [hnot_zero, ite_false_eq] at hres0
  cases hgcd_sub : gcd4Opt (biasAbs c0b) (biasAbs c1b) (biasAbs c2b) (biasAbs c3b) <;>
    rw [hgcd_sub] at hres0
  · cases hres0
  rename_i gSub
  dsimp (config := { zeta := false }) only at hres0
  have hgSub1 : gSub = 1 :=
    gcd4Opt_eq_one_of_primitive hcSub_prim hc0b_int hc1b_int hc2b_int hc3b_int hgcd_sub
  rw [hgSub1, (by rfl : Nat.beq 1 1 = true), ite_neg_true] at hres0
  have hnumQ_eq : Nat.sub rem0 (Nat.sub rem_last T0) = ns.S * qNat := by
    rw [nat_sub_eq, nat_sub_eq]; omega
  have hmodS : Nat.beq (Nat.mod (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S) 0 = true := by
    rw [hnumQ_eq, nat_mod_eq, Nat.mul_mod_right]; rfl
  change (if (!Nat.beq (Nat.mod (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S) 0) = true
    then StepL.fail else _) = _ at hres0
  rw [hmodS, ite_neg_true] at hres0
  replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨qNat', hqNat'_def, hres0⟩
  have hqNat'_eq : qNat' = qNat := by
    change Nat.div (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S = qNat' at hqNat'_def
    rw [← hqNat'_def, hnumQ_eq, nat_div_eq]; exact Nat.mul_div_right qNat (by omega)
  rw [hqNat'_eq] at hres0
  have hq_range : (Nat.ble ctx.minQ qNat && Nat.ble qNat ctx.maxQ) = true := by
    rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff]; exact ⟨hminQ_le, hmaxQ_ge⟩
  rw [hq_range, ite_neg_true] at hres0
  cases hkill : killedByBalls4 (Nat.mod c0b 1024) (Nat.mod c1b 1024)
      (Nat.mod c2b 1024) (Nat.mod c3b 1024) qNat fbs
  · rw [hkill, ite_false_eq] at hres0
    replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co0, hco0_def, hres0⟩
    replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co1, hco1_def, hres0⟩
    replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co2, hco2_def, hres0⟩
    replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨co3, hco3_def, hres0⟩
    cases hco_zb : (inZBSmall co0 && inZBSmall co1 && inZBSmall co2 && inZBSmall co3)
    · rw [hco_zb, ite_neg_false] at hres0; cases hres0
    rw [hco_zb, ite_neg_true] at hres0
    have hco_s : inZBSmall co0 = true ∧ inZBSmall co1 = true ∧
        inZBSmall co2 = true ∧ inZBSmall co3 = true := by
      simp only [Bool.and_eq_true] at hco_zb
      exact ⟨hco_zb.1.1.1, hco_zb.1.1.2, hco_zb.1.2, hco_zb.2⟩
    have hmw_s := mat4ToZB_eq_some hmw
    rw [hmw_eta] at hmw_s
    rcases hmw_s with ⟨hmr0, hmr1, hmr2, hmr3⟩
    have hco0_int : zbToInt co0 = cOrig 0 := by
      rw [← hco0_def]
      rw [biasDot4_spec (inZBSmall_spec hmr0.1.1) (inZBSmall_spec hmr0.2.1.1)
        (inZBSmall_spec hmr0.2.2.1.1) (inZBSmall_spec hmr0.2.2.2.1)
        (inZBSmall_spec hzb0) (inZBSmall_spec hzb1) (inZBSmall_spec hzb2) (inZBSmall_spec hzb3),
        hmr0.1.2, hmr0.2.1.2, hmr0.2.2.1.2, hmr0.2.2.2.2,
        hc0b_int, hc1b_int, hc2b_int, hc3b_int, ← hMw_c]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat4x4.toMat, Vec4.toFin]
    have hco1_int : zbToInt co1 = cOrig 1 := by
      rw [← hco1_def]
      rw [biasDot4_spec (inZBSmall_spec hmr1.1.1) (inZBSmall_spec hmr1.2.1.1)
        (inZBSmall_spec hmr1.2.2.1.1) (inZBSmall_spec hmr1.2.2.2.1)
        (inZBSmall_spec hzb0) (inZBSmall_spec hzb1) (inZBSmall_spec hzb2) (inZBSmall_spec hzb3),
        hmr1.1.2, hmr1.2.1.2, hmr1.2.2.1.2, hmr1.2.2.2.2,
        hc0b_int, hc1b_int, hc2b_int, hc3b_int, ← hMw_c]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat4x4.toMat, Vec4.toFin]
    have hco2_int : zbToInt co2 = cOrig 2 := by
      rw [← hco2_def]
      rw [biasDot4_spec (inZBSmall_spec hmr2.1.1) (inZBSmall_spec hmr2.2.1.1)
        (inZBSmall_spec hmr2.2.2.1.1) (inZBSmall_spec hmr2.2.2.2.1)
        (inZBSmall_spec hzb0) (inZBSmall_spec hzb1) (inZBSmall_spec hzb2) (inZBSmall_spec hzb3),
        hmr2.1.2, hmr2.2.1.2, hmr2.2.2.1.2, hmr2.2.2.2.2,
        hc0b_int, hc1b_int, hc2b_int, hc3b_int, ← hMw_c]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat4x4.toMat, Vec4.toFin]
    have hco3_int : zbToInt co3 = cOrig 3 := by
      rw [← hco3_def]
      rw [biasDot4_spec (inZBSmall_spec hmr3.1.1) (inZBSmall_spec hmr3.2.1.1)
        (inZBSmall_spec hmr3.2.2.1.1) (inZBSmall_spec hmr3.2.2.2.1)
        (inZBSmall_spec hzb0) (inZBSmall_spec hzb1) (inZBSmall_spec hzb2) (inZBSmall_spec hzb3),
        hmr3.1.2, hmr3.2.1.2, hmr3.2.2.1.2, hmr3.2.2.2.2,
        hc0b_int, hc1b_int, hc2b_int, hc3b_int, ← hMw_c]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat4x4.toMat, Vec4.toFin]
    cases hgcd_orig : gcd4Opt (biasAbs co0) (biasAbs co1) (biasAbs co2) (biasAbs co3) <;>
      rw [hgcd_orig] at hres0
    · cases hres0
    rename_i gOrig
    dsimp (config := { zeta := false }) only at hres0
    have hgOrig1 : gOrig = 1 :=
      gcd4Opt_eq_one_of_primitive hcOrig_prim hco0_int hco1_int hco2_int hco3_int hgcd_orig
    rw [hgOrig1, (by rfl : Nat.beq 1 1 = true), ite_neg_true] at hres0
    cases hpi : piC4Mat bm5 (Nat.mod co0 5) (Nat.mod co1 5) (Nat.mod co2 5) (Nat.mod co3 5) <;>
      rw [hpi] at hres0
    · cases hres0
    rename_i m3
    dsimp (config := { zeta := false }) only at hres0
    rcases piC4Mat_eq_some_spec (bm5_toZMod5_of_col4Spec hcols) hAc (hu ▸ hind)
      (zb_mod5_lt_and_cast hco0_int) (zb_mod5_lt_and_cast hco1_int)
      (zb_mod5_lt_and_cast hco2_int) (zb_mod5_lt_and_cast hco3_int) hpi with
      ⟨_, A3, _, hind3⟩
    have hadm3 : isAdmMod5_3x6 m3 = true := isAdmMod5_3x6_of_colsPairwiseIndep hind3
    rw [hadm3, ite_neg_true] at hres0
    cases es0In <;> [cases hres0; skip]
    rename_i e certRest
    dsimp (config := { zeta := false }) only at hres0
    extract_lets tag at hres0
    replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨pay, _, hres0⟩
    dsimp only at hres0
    cases htag1 : Nat.beq tag 1
    · rw [htag1, ite_false_eq] at hres0
      cases htag2 : Nat.beq tag 2
      · rw [htag2, ite_false_eq, ite_false_eq] at hres0; cases hres0
      · rw [htag2, ite_true_eq] at hres0
        cases hedge : checkActiveEdge23 sixTorusD3MinTree nd.dG bzb vjMB co0 co1 co2 co3 qNat pay
        · rw [hedge, ite_false_eq] at hres0; cases hres0
        · exact checkActiveEdge23_sound hD3 hg hcols hu hAR hind hno_pt hcOrig_prim hq_ge1
            hAc hq_eq hmin₀
            ⟨hco_s.1, hco0_int⟩ ⟨hco_s.2.1, hco1_int⟩ ⟨hco_s.2.2.1, hco2_int⟩
            ⟨hco_s.2.2.2, hco3_int⟩ hedge
    · rw [htag1, ite_true_eq] at hres0
      cases hlift : checkLiftedBall4 bmQ vjMB w0 w1 w2 w3 w4 w5 co0 co1 co2 co3 qNat pay
      · rw [hlift, ite_false_eq] at hres0; cases hres0
      · exact False.elim (hno_pt (checkLiftedBall4_sound hg hcols hu hAR hcOrig_prim hq_ge1
          hAc hq_eq hmin₀
          ⟨hco_s.1, hco0_int⟩ ⟨hco_s.2.1, hco1_int⟩ ⟨hco_s.2.2.1, hco2_int⟩
          ⟨hco_s.2.2.2, hco3_int⟩ hlift))
  · rw [hfbs_eq] at hkill
    exact False.elim (hno_pt (killedByBalls4_sound hg hu hAR hMw_c hcOrig_prim hq_ge1
      hAc hq_eq hmin₀
      ⟨hzb0, hc0b_int⟩ ⟨hzb1, hc1b_int⟩ ⟨hzb2, hc2b_int⟩ ⟨hzb3, hc3b_int⟩
      hballs hkill))

private theorem sixTorus_d2_node_sound
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {nd : NodeD2} (hver : NodeD2Verified sixTorusD3MinTree nd)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 4) ℤ}
    {R : Matrix (Fin 4) (Fin 2) ℤ} (hu : u = A * nd.B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    (hmin_parent : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 →
      (3 * nd.dG * nd.minMNum : ℤ) ≤ (4 * nd.minMDen : ℤ) * (c' ⬝ᵥ (nd.adj.toMat *ᵥ c'))) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  have hunify :
      ∃ (balls : List Ball4) (ctx : CtxD2),
        checkGramInv4 (gram4 nd.B) nd.adj nd.dG = true ∧
        balls.all (checkBall4 nd.B nd.dG nd.adj) = true ∧
        buildCtxD2 nd balls = some ctx ∧
        (Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ = false →
          ∀ w ∈ validD2Lines nd.B,
            ∃ (ws : List (Nat × Nat × Nat × Nat)) (subs : List (Mat4x4 × SOS4))
              (es esFinal : List Nat),
              w ∈ ws ∧
              runD2LinesLoop sixTorusD3MinTree nd.adj ctx ws subs es = .ok esFinal) := by
    rcases hver with ⟨balls, subs, es, hfull⟩ | ⟨balls, ctx, slices, hmeta, hslices⟩
    · unfold checkD2FullNode at hfull
      extract_lets at hfull
      cases hgi : checkGramInv4 (gram4 nd.B) nd.adj nd.dG
      · rw [hgi, ite_neg_false] at hfull; cases hfull
      rw [hgi, ite_neg_true] at hfull
      cases hba : balls.all (checkBall4 nd.B nd.dG nd.adj)
      · rw [hba, ite_neg_false] at hfull; cases hfull
      rw [hba, ite_neg_true] at hfull
      cases hctx : buildCtxD2 nd balls <;> rw [hctx] at hfull
      · cases hfull
      rename_i ctx
      dsimp (config := { zeta := false }) only at hfull
      refine ⟨balls, ctx, rfl, hba, hctx, fun hpruned w hw ↦ ?_⟩
      rw [hpruned, ite_false_eq] at hfull
      unfold checkD2LinesSlice at hfull
      cases hrun : runD2LinesLoop sixTorusD3MinTree nd.adj ctx (validD2Lines nd.B) subs es <;>
        rw [hrun] at hfull
      · cases hfull
      rename_i esFinal
      exact ⟨validD2Lines nd.B, subs, es, esFinal, hw, hrun⟩
    · unfold checkD2NodeMeta at hmeta
      simp only [Bool.and_eq_true] at hmeta
      rcases hmeta with ⟨⟨hgi, hba⟩, hrest⟩
      cases hctx : buildCtxD2 nd balls <;> rw [hctx] at hrest
      · cases hrest
      rename_i built
      dsimp (config := { zeta := false }) only at hrest
      rw [Bool.and_eq_true] at hrest
      rcases hrest with ⟨heq_ctx, hws_part⟩
      have hbuilt_eq : built = ctx := checkCtxD2Eq_eq heq_ctx
      subst hbuilt_eq
      refine ⟨balls, built, hgi, hba, hctx, fun hpruned w hw ↦ ?_⟩
      rw [hpruned, ite_false_eq] at hws_part
      have hflat_eq : slices.flatten = validD2Lines nd.B := by
        refine checkD2NodeMeta_eqWs (fun ⟨a0,a1,a2,a3⟩ ⟨b0,b1,b2,b3⟩ hh ↦ ?_) _ _ hws_part
        simp only [Bool.and_eq_true, nat_beq_iff] at hh
        rcases hh with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
      rw [← hflat_eq] at hw
      rcases List.mem_flatten.mp hw with ⟨ws, hws_mem, hw_ws⟩
      rcases hslices ws hws_mem with ⟨subs, es, hslice_ok⟩
      unfold checkD2LinesSlice at hslice_ok
      cases hrun : runD2LinesLoop sixTorusD3MinTree nd.adj built ws subs es <;>
        rw [hrun] at hslice_ok
      · cases hslice_ok
      rename_i esFinal
      exact ⟨ws, subs, es, esFinal, hw_ws, hrun⟩
  rcases hunify with ⟨balls, ctx, hgi, hba, hctx, hcover⟩
  rcases checkGramInv4_spec hgi with ⟨hdG_ge1, hdetG, hGadj, hadjG, hadjSym⟩
  have hg : ValidGram 4 nd.B.toMat (gram4 nd.B).toMat nd.adj.toMat (nd.dG : ℤ) :=
    ⟨gram4_toMat nd.B, by omega, hdetG, hGadj, hadjG, hadjSym⟩
  have hballs : ∀ b ∈ balls, checkBall4 nd.B nd.dG nd.adj b = true := List.all_eq_true.mp hba
  unfold buildCtxD2 at hctx
  cases hmden : Nat.ble 1 nd.minMDen
  · rw [hmden, ite_neg_false] at hctx; cases hctx
  rw [hmden, ite_neg_true] at hctx
  have hmden_ge1 : 1 ≤ nd.minMDen := nat_ble_iff.mp hmden
  cases hballs_case : balls <;> rw [hballs_case] at hctx
  · cases hctx
  rename_i b0 bsRest
  cases hcols_opt : buildMat4x6Cols nd.B nd.adj <;> rw [hcols_opt] at hctx
  · cases hctx
  rename_i colsTuple
  rcases colsTuple with ⟨bm5, bmQ, bzb, vjMB, ⟨w0, w1, w2, w3, w4, w5⟩⟩
  dsimp only at hctx
  cases hnhi : (!Nat.ble 1 (nd.dG * 7 * b0.rden) || !Nat.ble 1 (12 * b0.rnum))
  · rw [hnhi, ite_false_eq] at hctx
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_iff] at hnhi
    injection hctx with hctx_eq
    have hcols := buildMat4x6Cols_spec hcols_opt
    rcases hg.exists_shortest_primitive_kernel (by omega) hAR with
      ⟨cOrig₀, qNat, hq_ge1, hcOrig₀_prim, hAc₀, hq₀_eq, hmin₀⟩
    have hminQ_le : ctx.minQ ≤ qNat := by
      have h1 := hmin_parent cOrig₀ hcOrig₀_prim.1 hAc₀
      rw [hq₀_eq] at h1
      have h1N : 3 * nd.dG * nd.minMNum ≤ (4 * nd.minMDen) * qNat := by exact_mod_cast h1
      rw [← hctx_eq]; dsimp only
      simp only [nat_div_eq, nat_add_eq, nat_sub_eq]
      exact div_ceil_le_of_mul_le (by omega) h1N
    have hmaxQ_ge : qNat ≤ ctx.maxQ := by
      have hb0_ok : checkBall4 nd.B nd.dG nd.adj b0 = true :=
        hballs b0 (by rw [hballs_case]; exact List.mem_cons_self)
      rw [← hctx_eq]; dsimp only
      simp only [nat_div_eq, nat_sub_eq]
      exact d2_maxQ_bound hg hb0_ok hu hAR hno_pt hcOrig₀_prim hq_ge1 hAc₀ hq₀_eq hmin₀
        hnhi.1 hnhi.2
    cases hpruned : Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ
    · rcases validD2Lines_complete hcOrig₀_prim hAc₀ (hu ▸ hind) with ⟨w, hw_mem, z₀, hz₀⟩
      rcases hcover hpruned w hw_mem with ⟨ws, subs, es, esFinal, hw_ws, hrun⟩
      have hctx_eta' : CtxD2.mk nd.dG ctx.minQ ctx.maxQ bm5 bmQ bzb vjMB
          w0 w1 w2 w3 w4 w5 (b0 :: bsRest) = ctx := by
        rw [← hctx_eq]
      exact sixTorus_d2_line_sound hD3 hg (hballs_case ▸ hballs) hcols hctx_eta'
        hu hAR hind hno_pt hq_ge1 hcOrig₀_prim hAc₀ hq₀_eq hmin₀ hminQ_le hmaxQ_ge
        hz₀ hw_ws hrun
    · have hbad : ctx.maxQ + 1 ≤ ctx.minQ := by
        simpa only [nat_add_eq] using nat_ble_iff.mp hpruned
      omega
  · rw [hnhi, ite_true_eq] at hctx; cases hctx

/-! ### Section 6: Depth `1` (`d = 5 → 4`) Active Edges, Slicing Coverage, and `NodeD1Verified` -/

private lemma nodeD2_validGram_of_verified {nd : NodeD2}
    (hver : NodeD2Verified sixTorusD3MinTree nd) :
    ValidGram 4 nd.B.toMat (gram4 nd.B).toMat nd.adj.toMat (nd.dG : ℤ) := by
  have hgi : checkGramInv4 (gram4 nd.B) nd.adj nd.dG = true := by
    rcases hver with ⟨balls, subs, es, hfull⟩ | ⟨balls, ctx, slices, hmeta, _⟩
    · unfold checkD2FullNode at hfull
      extract_lets at hfull
      cases hg : checkGramInv4 (gram4 nd.B) nd.adj nd.dG
      · rw [hg, ite_neg_false] at hfull; cases hfull
      · rfl
    · unfold checkD2NodeMeta at hmeta
      simp only [Bool.and_eq_true] at hmeta
      exact hmeta.1.1
  rcases checkGramInv4_spec hgi with ⟨hdG_ge1, hdetG, hGadj, hadjG, hadjSym⟩
  exact ⟨gram4_toMat nd.B, by omega, hdetG, hGadj, hadjG, hadjSym⟩

private lemma checkActiveEdge12_sound
    (hD2 : ∀ idx < 634, NodeD2Verified sixTorusD3MinTree (sixTorusD2Tree.getD idx dfltNodeD2))
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {B : Mat5x6} {dG : Nat} {adj : Mat5x5}
    (hg : ValidGram 5 B.toMat (gram5 B).toMat adj.toMat (dG : ℤ))
    {bm5 bmQ bzb vjMB : Mat5x6Cols} {wj : Fin 6 → Nat}
    (hcols : Col5Spec B.toMat adj.toMat bm5 bmQ bzb vjMB wj)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 5) ℤ}
    {R : Matrix (Fin 5) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {c : Fin 5 → ℤ} {qEdge : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qEdge) (hAc : A *ᵥ c = 0)
    (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qEdge : ℤ))
    (hmin : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qEdge : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    {c0b c1b c2b c3b c4b pay : Nat}
    (hc0 : inZBSmall c0b = true ∧ zbToInt c0b = c 0)
    (hc1 : inZBSmall c1b = true ∧ zbToInt c1b = c 1)
    (hc2 : inZBSmall c2b = true ∧ zbToInt c2b = c 2)
    (hc3 : inZBSmall c3b = true ∧ zbToInt c3b = c 3)
    (hc4 : inZBSmall c4b = true ∧ zbToInt c4b = c 4)
    (hok : checkActiveEdge12 sixTorusD2MinTree dG bzb vjMB c0b c1b c2b c3b c4b qEdge pay = true) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  unfold checkActiveEdge12 at hok
  replace hok := forceNat_elim hok; rcases hok with ⟨tidx, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨p1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨sigEnc, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨epsEnc, _, hok⟩
  rcases sixTorusD2MinTree_canon_idx tidx with ⟨idx, hidx_lt, hcanon⟩
  rw [hcanon] at hok
  let ndChild := sixTorusD2Tree.getD idx dfltNodeD2
  have hverChild : NodeD2Verified sixTorusD3MinTree ndChild := hD2 idx hidx_lt
  have hgChild := nodeD2_validGram_of_verified hverChild
  have hmatch : checkNodeD2MinMatch ndChild (sixTorusD2MinTree.getD idx dfltD2Min) = true :=
    checkD2MinTreeRange_at 634 0 idx sixTorus_d2MinTree_ok (Nat.zero_le _) (by omega)
  have hm_spec := checkNodeD2MinMatch_spec hmatch
  rcases hmin_eta : sixTorusD2MinTree.getD idx dfltD2Min with
    ⟨⟨tr0, tr1, tr2, tr3⟩, tMinMNum, tMinMDen, tDG⟩
  rw [hmin_eta] at hok hm_spec
  dsimp (config := { zeta := false }) only at hok hm_spec
  rcases hm_spec with ⟨hnum_eq, hden_eq, hdG_eq, htr0_s, htr1_s, htr2_s, htr3_s⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j0, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j2, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j3, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j4, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨j5, _, hok⟩
  cases hguard : (Nat.ble 1 tMinMDen && Nat.beq tDG qEdge &&
      Nat.ble (Nat.mul tMinMNum dG) (Nat.mul qEdge tMinMDen) &&
      validPerm6 j0 j1 j2 j3 j4 j5)
  · rw [hguard, ite_neg_false] at hok; cases hok
  rw [hguard, ite_neg_true] at hok
  simp only [Bool.and_eq_true, nat_ble_iff, nat_beq_iff, nat_mul_eq] at hguard
  rcases hguard with ⟨⟨⟨_, htDG_eq⟩, hineq_edge⟩, hperm⟩
  rcases validPerm6_spec hperm with ⟨σ, hj0, hj1, hj2, hj3, hj4, hj5⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e0, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e1, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e2, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e3, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e4, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨e5, _, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨p0, hp0_def, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨p1c, hp1_def, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨p2, hp2_def, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨p3, hp3_def, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨p4, hp4_def, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨p5, hp5_def, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨m0, _, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨m1, _, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨m2, _, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨m3, _, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨m4, _, hok⟩
  replace hok := forceCol5_elim hok; rcases hok with ⟨m5, _, hok⟩
  replace hok := forceNat_elim hok; rcases hok with ⟨base, _, hok⟩
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hr0_ok, hr1_ok⟩, hr2_ok⟩, hr3_ok⟩
  let ε : Fin 6 → ℤ := ![eSign e0, eSign e1, eSign e2, eSign e3, eSign e4, eSign e5]
  have hε : ∀ k : Fin 6, ε k = 1 ∨ ε k = -1 := by
    intro k; fin_cases k <;> exact eSign_one_or_neg_one _
  let P := signedPermMat σ ε
  let BP : Matrix (Fin 5) (Fin 6) ℤ := B.toMat * P
  have hbzb_col : ∀ k : Fin 6,
      Col5ZBSpec (bzb.col (σ k).val) (fun i ↦ B.toMat i (σ k)) := by
    intro k
    have hs := hcols (σ k)
    exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  have hp_spec : ∀ (k : Fin 6) (ek : Nat), ε k = eSign ek →
      Col5ZBSpec (negCol5ZB ek (bzb.col (σ k).val)) (fun i ↦ BP i k) := by
    intro k ek hek
    have h1 := negCol5ZB_spec ek (hbzb_col k)
    have hfn : (fun i ↦ B.toMat i (σ k) * eSign ek) = (fun i ↦ BP i k) := by
      ext i; dsimp [BP, P]; rw [mul_signedPermMat_apply, hek]
    rwa [hfn] at h1
  have hp0 : Col5ZBSpec p0 (fun i ↦ BP i 0) := hp0_def ▸ hj0 ▸ hp_spec 0 e0 rfl
  have hp1 : Col5ZBSpec p1c (fun i ↦ BP i 1) := hp1_def ▸ hj1 ▸ hp_spec 1 e1 rfl
  have hp2 : Col5ZBSpec p2 (fun i ↦ BP i 2) := hp2_def ▸ hj2 ▸ hp_spec 2 e2 rfl
  have hp3 : Col5ZBSpec p3 (fun i ↦ BP i 3) := hp3_def ▸ hj3 ▸ hp_spec 3 e3 rfl
  have hp4 : Col5ZBSpec p4 (fun i ↦ BP i 4) := hp4_def ▸ hj4 ▸ hp_spec 4 e4 rfl
  have hp5 : Col5ZBSpec p5 (fun i ↦ BP i 5) := hp5_def ▸ hj5 ▸ hp_spec 5 e5 rfl
  rcases checkRowU5_sound hc0 hc1 hc2 hc3 hc4 hp0 hp1 hp2 hp3 hp4 hp5 htr0_s hr0_ok with
    ⟨uRow0, hu0c, hu0B⟩
  rcases checkRowU5_sound hc0 hc1 hc2 hc3 hc4 hp0 hp1 hp2 hp3 hp4 hp5 htr1_s hr1_ok with
    ⟨uRow1, hu1c, hu1B⟩
  rcases checkRowU5_sound hc0 hc1 hc2 hc3 hc4 hp0 hp1 hp2 hp3 hp4 hp5 htr2_s hr2_ok with
    ⟨uRow2, hu2c, hu2B⟩
  rcases checkRowU5_sound hc0 hc1 hc2 hc3 hc4 hp0 hp1 hp2 hp3 hp4 hp5 htr3_s hr3_ok with
    ⟨uRow3, hu3c, hu3B⟩
  let U' : Matrix (Fin 4) (Fin 5) ℤ := Matrix.of ![uRow0, uRow1, uRow2, uRow3]
  have hU'c : U' *ᵥ c = 0 := by
    ext r; fin_cases r
    · exact hu0c
    · exact hu1c
    · exact hu2c
    · exact hu3c
  have hU'BP : U' * BP = ndChild.B.toMat := by
    ext r k; fin_cases r
    · simpa [U', Matrix.mul_apply] using hu0B k
    · simpa [U', Matrix.mul_apply] using hu1B k
    · simpa [U', Matrix.mul_apply] using hu2B k
    · simpa [U', Matrix.mul_apply] using hu3B k
  have hgram_eq : U' * (gram5 B).toMat * U'ᵀ = (gram4 ndChild.B).toMat := by
    have htr : (U' * BP)ᵀ = BPᵀ * U'ᵀ := Matrix.transpose_mul U' BP
    calc
      U' * (gram5 B).toMat * U'ᵀ
        = U' * (BP * BPᵀ) * U'ᵀ := by
            rw [hg.hG, ← gram_mul_signedPermMat B.toMat σ ε hε]
      _ = (U' * BP) * (BPᵀ * U'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (U' * BP) * (U' * BP)ᵀ := by rw [htr]
      _ = ndChild.B.toMat * ndChild.B.toMatᵀ := by rw [hU'BP]
      _ = (gram4 ndChild.B).toMat := hgChild.hG.symm
  have hdetU' : Matrix.det (U' * (gram5 B).toMat * U'ᵀ) = c ⬝ᵥ (adj.toMat *ᵥ c) := by
    rw [hgram_eq, hgChild.hdetG, hdG_eq, htDG_eq, hq_eq]
  rcases unimodular_factor_of_det_eq_quad_adj hc_prim (ne_of_gt hg.hdG_pos) hg.hdetG hg.hGadj
      hU'c (by omega) hdetU' with ⟨V', s₀, hU'V', _, hV'U'⟩
  let uChild := u * P
  let AChild := A * V'
  let RChild := U' * R
  have huChild : uChild = AChild * ndChild.B.toMat := by
    calc
      u * P = A * BP := by rw [hu, Matrix.mul_assoc]
      _ = ((A * V') * U') * BP := by rw [project_left_mul_eq hAc hV'U']
      _ = (A * V') * (U' * BP) := Matrix.mul_assoc _ _ _
      _ = AChild * ndChild.B.toMat := by rw [hU'BP]
  have hARChild : AChild * RChild = 1 := right_inv_project hAR hAc hV'U'
  have hindChild : ColsPairwiseIndepMod5 (intMatToZMod5 uChild) :=
    hind.mul_signedPermMat σ hε
  have hno_ptChild :
      ¬ ∃ x ∈ subtorusFromGenerators uChild, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) :=
    no_fifth_point_mul_signedPermMat σ ε hε hno_pt
  have hdG_ge1 : 1 ≤ dG := by
    have : (0 : ℤ) < (dG : ℤ) := hg.hdG_pos; omega
  have hminChild : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → AChild *ᵥ c' = 0 →
      (3 * ndChild.dG * ndChild.minMNum : ℤ) ≤
        (4 * ndChild.minMDen : ℤ) * (c' ⬝ᵥ (ndChild.adj.toMat *ᵥ c')) := by
    intro c' hc'_nz hAVc'
    have hadjG' : ndChild.adj.toMat * (gram4 ndChild.B).toMat =
        (qEdge : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
      rw [hgChild.hadjG, hdG_eq, htDG_eq]
    have hkz := hg.kz_three_quarters_bound (q₁ := (qEdge : ℤ)) (by omega) hAc hq_eq hmin
      hU'c hU'V' hV'U' hgram_eq.symm hadjG' hc'_nz hAVc'
    have hbd := kz_child_minM_bound hdG_ge1 hineq_edge hkz
    rwa [← hnum_eq, ← hden_eq, ← htDG_eq, ← hdG_eq] at hbd
  have hchild_g2 :=
    sixTorus_d2_node_sound hD3 hverChild huChild hARChild hindChild hno_ptChild hminChild
  exact isSignedCoordPerm_trans
    (isSignedCoordPerm_subtorusFromGenerators_mul_signedPermMat u σ ε hε) hchild_g2

private lemma sos5Loop0_at (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh0 c1 c2 c3 c4 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos5Loop0 d2Tree ctx sh0 c1 c2 c3 c4 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos5Loop0 d2Tree ctx sh0 c1 c2 c3 c4 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  rcases ctx with ⟨dG, minQ, maxQ, rem0, bm5, bmQ, bzb, vjMB, w0, w1, w2, w3, w4, w5, ns, fbs⟩
  dsimp only [sos5Loop0] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos5Loop1_at (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh1 c2 c3 c4 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos5Loop1 d2Tree ctx sh1 c2 c3 c4 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos5Loop1 d2Tree ctx sh1 c2 c3 c4 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos5Loop1] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos5Loop2_at (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh2 c3 c4 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos5Loop2 d2Tree ctx sh2 c3 c4 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos5Loop2 d2Tree ctx sh2 c3 c4 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos5Loop2] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma sos5Loop3_at (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh3 c4 rem : Nat) (hz : Bool) :
    ∀ (cnt start target : Nat) (es esOut : List Nat),
      sos5Loop3 d2Tree ctx sh3 c4 rem hz cnt start es = .ok esOut →
      start ≤ target → target < start + cnt →
      ∃ esIn esMid : List Nat,
        sos5Loop3 d2Tree ctx sh3 c4 rem hz 1 target esIn = .ok esMid := by
  apply loop_extract_at
  intro cnt cur es esOut hok
  dsimp only [sos5Loop3] at hok ⊢
  rcases forceNat_bind_uncons hok with ⟨es', h1, h2⟩
  exact ⟨es', h1, by simpa only [forceNat, nat_add_eq] using h2⟩

private lemma runD1WorkList_mem_c3 (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (c4 sh3 rem3 : Nat) (hz4 : Bool) (lo3 cnt3 : Nat) :
    ∀ (ws : List D1Work) (es esOut : List Nat),
      runD1WorkList d2Tree ctx ws es = .ok esOut →
      D1Work.c3Range c4 sh3 rem3 hz4 lo3 cnt3 ∈ ws →
      ∃ esIn esMid : List Nat,
        sos5Loop3 d2Tree ctx sh3 c4 rem3 hz4 cnt3 lo3 esIn = .ok esMid
  | [], _, _, _, hmem => by cases hmem
  | .c3Range c4' sh3' rem3' hz4' lo3' cnt3' :: rest, es, esOut, hok, hmem => by
    rw [runD1WorkList.eq_2] at hok
    rcases if_neg_stepL_ok hok with ⟨_, hok⟩
    cases hloop : sos5Loop3 d2Tree ctx sh3' c4' rem3' hz4' cnt3' lo3' es <;> rw [hloop] at hok
    · cases hok
    rename_i es'
    dsimp only at hok
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hc4 hsh3 hrem3 hhz4 hlo3 hcnt3
      subst hc4 hsh3 hrem3 hhz4 hlo3 hcnt3
      exact ⟨es, es', hloop⟩
    · exact runD1WorkList_mem_c3 d2Tree ctx c4 sh3 rem3 hz4 lo3 cnt3 rest es' esOut hok htail
  | .c2Range c4' c3' sh2' rem2' hz3' lo2' cnt2' :: rest, es, esOut, hok, hmem => by
    rw [runD1WorkList.eq_3] at hok
    rcases if_neg_stepL_ok hok with ⟨_, hok⟩
    cases hloop : sos5Loop2 d2Tree ctx sh2' c3' c4' rem2' hz3' cnt2' lo2' es <;> rw [hloop] at hok
    · cases hok
    rename_i es'
    dsimp only at hok
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
    · exact runD1WorkList_mem_c3 d2Tree ctx c4 sh3 rem3 hz4 lo3 cnt3 rest es' esOut hok htail

private lemma runD1WorkList_mem_c2 (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (c4 c3 sh2 rem2 : Nat) (hz3 : Bool) (lo2 cnt2 : Nat) :
    ∀ (ws : List D1Work) (es esOut : List Nat),
      runD1WorkList d2Tree ctx ws es = .ok esOut →
      D1Work.c2Range c4 c3 sh2 rem2 hz3 lo2 cnt2 ∈ ws →
      ∃ esIn esMid : List Nat,
        sos5Loop2 d2Tree ctx sh2 c3 c4 rem2 hz3 cnt2 lo2 esIn = .ok esMid
  | [], _, _, _, hmem => by cases hmem
  | .c3Range c4' sh3' rem3' hz4' lo3' cnt3' :: rest, es, esOut, hok, hmem => by
    rw [runD1WorkList.eq_2] at hok
    rcases if_neg_stepL_ok hok with ⟨_, hok⟩
    cases hloop : sos5Loop3 d2Tree ctx sh3' c4' rem3' hz4' cnt3' lo3' es <;> rw [hloop] at hok
    · cases hok
    rename_i es'
    dsimp only at hok
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
    · exact runD1WorkList_mem_c2 d2Tree ctx c4 c3 sh2 rem2 hz3 lo2 cnt2 rest es' esOut hok htail
  | .c2Range c4' c3' sh2' rem2' hz3' lo2' cnt2' :: rest, es, esOut, hok, hmem => by
    rw [runD1WorkList.eq_3] at hok
    rcases if_neg_stepL_ok hok with ⟨_, hok⟩
    cases hloop : sos5Loop2 d2Tree ctx sh2' c3' c4' rem2' hz3' cnt2' lo2' es <;> rw [hloop] at hok
    · cases hok
    rename_i es'
    dsimp only at hok
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hc4 hc3 hsh2 hrem2 hhz3 hlo2 hcnt2
      subst hc4 hc3 hsh2 hrem2 hhz3 hlo2 hcnt2
      exact ⟨es, es', hloop⟩
    · exact runD1WorkList_mem_c2 d2Tree ctx c4 c3 sh2 rem2 hz3 lo2 cnt2 rest es' esOut hok htail

private lemma bool_beq_iff {a b : Bool} : Bool.beq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma coversD1C2_sub (c4 c3 sh2 rem2 : Nat) (hz3 : Bool) :
    ∀ (fuel remCnt2 cur2 : Nat) (ws wsOut : List D1Work),
      coversD1C2 c4 c3 sh2 rem2 hz3 fuel remCnt2 cur2 ws = some wsOut →
      ∀ item ∈ wsOut, item ∈ ws
  | _, 0, _, ws, wsOut, hcov => by
    rw [coversD1C2.eq_1] at hcov
    injection hcov with heq; subst heq; exact fun _ h ↦ h
  | 0, _ + 1, _, _, _, hcov => by cases hcov
  | _ + 1, _ + 1, _, [], _, hcov => by cases hcov
  | _ + 1, _ + 1, _, .c3Range _ _ _ _ _ _ :: _, _, hcov => by cases hcov
  | fuel + 1, remCnt2 + 1, cur2, .c2Range c4' c3' sh2' rem2' hz3' lo2' k2 :: rest, wsOut, hcov => by
    rw [coversD1C2.eq_3] at hcov
    cases hcond : (Nat.beq c4' c4 && Nat.beq c3' c3 && Nat.beq sh2' sh2 &&
        Nat.beq rem2' rem2 && Bool.beq hz3' hz3 && Nat.beq lo2' cur2 &&
        Nat.ble 1 k2 && Nat.ble k2 (remCnt2 + 1))
    · rw [hcond, ite_false_eq] at hcov; cases hcov
    · rw [hcond, ite_true_eq] at hcov
      intro item hitem
      exact List.mem_cons_of_mem _ (coversD1C2_sub c4 c3 sh2 rem2 hz3 fuel _ _ rest wsOut hcov item hitem)

private lemma coversD1C2_at (c4 c3 sh2 rem2 : Nat) (hz3 : Bool) (c2b : Nat) :
    ∀ (fuel remCnt2 cur2 : Nat) (ws wsOut : List D1Work),
      coversD1C2 c4 c3 sh2 rem2 hz3 fuel remCnt2 cur2 ws = some wsOut →
      cur2 ≤ c2b → c2b < cur2 + remCnt2 →
      ∃ lo2 k2 : Nat,
        D1Work.c2Range c4 c3 sh2 rem2 hz3 lo2 k2 ∈ ws ∧
        lo2 ≤ c2b ∧ c2b < lo2 + k2
  | _, 0, _, _, _, _, hlo, hhi => by omega
  | 0, _ + 1, _, _, _, hcov, _, _ => by cases hcov
  | _ + 1, _ + 1, _, [], _, hcov, _, _ => by cases hcov
  | _ + 1, _ + 1, _, .c3Range _ _ _ _ _ _ :: _, _, hcov, _, _ => by cases hcov
  | fuel + 1, remCnt2 + 1, cur2, .c2Range c4' c3' sh2' rem2' hz3' lo2' k2 :: rest,
      wsOut, hcov, hlo, hhi => by
    rw [coversD1C2.eq_3] at hcov
    cases hcond : (Nat.beq c4' c4 && Nat.beq c3' c3 && Nat.beq sh2' sh2 &&
        Nat.beq rem2' rem2 && Bool.beq hz3' hz3 && Nat.beq lo2' cur2 &&
        Nat.ble 1 k2 && Nat.ble k2 (remCnt2 + 1))
    · rw [hcond, ite_false_eq] at hcov; cases hcov
    · rw [hcond, ite_true_eq] at hcov
      simp only [Bool.and_eq_true, nat_beq_iff, bool_beq_iff, nat_ble_iff] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk2_lo⟩, hk2_hi⟩
      by_cases hhit : c2b < lo2' + k2
      · exact ⟨lo2', k2, List.mem_cons_self, hlo, hhit⟩
      · rcases coversD1C2_at c4' c3' sh2' rem2' hz3' c2b fuel
            (Nat.sub (remCnt2 + 1) k2) (Nat.add lo2' k2) rest wsOut hcov
            (by simp only [nat_add_eq]; omega)
            (by simp only [nat_add_eq, nat_sub_eq]; omega) with ⟨lo2'', k2'', hmem, h1, h2⟩
        exact ⟨lo2'', k2'', List.mem_cons_of_mem _ hmem, h1, h2⟩

private lemma coversD1C3_nonC3_step_sub {ns : NatSOS5} {c4 sh3 rem3 : Nat} {hz4 : Bool}
    {fuel remCnt3 cur3 : Nat} {ws wsOut : List D1Work}
    (hnon : ∀ c4' sh3' rem3' hz4' lo3' k3 rest,
      ws = D1Work.c3Range c4' sh3' rem3' hz4' lo3' k3 :: rest → False)
    (hcov : coversD1C3 ns c4 sh3 rem3 hz4 (fuel + 1) (remCnt3 + 1) cur3 ws = some wsOut) :
    ∃ ws' : List D1Work,
      (∀ item ∈ ws', item ∈ ws) ∧
      coversD1C3 ns c4 sh3 rem3 hz4 fuel remCnt3 (Nat.add cur3 1) ws' = some wsOut := by
  rw [coversD1C3.eq_4 ns c4 sh3 rem3 hz4 cur3 ws fuel remCnt3 hnon] at hcov
  cases hble : Nat.ble
      (Nat.mul ns.a3 (Nat.mul (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 cur3) sh3) (Nat.mul ZB ns.l33)))
                              (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 cur3) sh3) (Nat.mul ZB ns.l33)))))
      rem3
  · rw [hble, ite_false_eq] at hcov
    exact ⟨ws, fun _ h ↦ h, hcov⟩
  · rw [hble, ite_true_eq] at hcov
    dsimp only at hcov
    cases hsq : isqrtChecked _ <;> rw [hsq] at hcov
    · cases hcov
    dsimp only at hcov
    cases hsb : sosBoundsOpt _ _ _ _ <;> rw [hsb] at hcov
    · cases hcov
    rename_i bnd2
    rcases bnd2 with ⟨cnt2, lo2⟩
    dsimp only at hcov
    cases hc2 : coversD1C2 _ _ _ _ _ cnt2 cnt2 lo2 ws <;> rw [hc2] at hcov
    · cases hcov
    rename_i ws'
    dsimp only at hcov
    exact ⟨ws', coversD1C2_sub _ _ _ _ _ cnt2 cnt2 lo2 ws ws' hc2, hcov⟩

private lemma coversD1C3_sub (ns : NatSOS5) (c4 sh3 rem3 : Nat) (hz4 : Bool) :
    ∀ (fuel remCnt3 cur3 : Nat) (ws wsOut : List D1Work),
      coversD1C3 ns c4 sh3 rem3 hz4 fuel remCnt3 cur3 ws = some wsOut →
      ∀ item ∈ wsOut, item ∈ ws
  | _, 0, _, ws, wsOut, hcov => by
    rw [coversD1C3.eq_1] at hcov
    injection hcov with heq; subst heq; exact fun _ h ↦ h
  | 0, _ + 1, _, _, _, hcov => by cases hcov
  | fuel + 1, remCnt3 + 1, cur3, .c3Range c4' sh3' rem3' hz4' lo3' k3 :: rest, wsOut, hcov => by
    rw [coversD1C3.eq_3] at hcov
    cases hcond : (Nat.beq c4' c4 && Nat.beq sh3' sh3 && Nat.beq rem3' rem3 &&
        Bool.beq hz4' hz4 && Nat.beq lo3' cur3 && Nat.ble 1 k3 && Nat.ble k3 (remCnt3 + 1))
    · rw [hcond, ite_false_eq] at hcov; cases hcov
    · rw [hcond, ite_true_eq] at hcov
      intro item hitem
      exact List.mem_cons_of_mem _
        (coversD1C3_sub ns c4 sh3 rem3 hz4 fuel _ _ rest wsOut hcov item hitem)
  | fuel + 1, remCnt3 + 1, cur3, [], wsOut, hcov => by
    rcases coversD1C3_nonC3_step_sub (by intro _ _ _ _ _ _ _ h; cases h) hcov with ⟨ws', hsub1, hcov'⟩
    exact fun item hitem ↦ hsub1 item (coversD1C3_sub ns c4 sh3 rem3 hz4 fuel remCnt3 _ ws' wsOut hcov' item hitem)
  | fuel + 1, remCnt3 + 1, cur3, .c2Range a b c d e f g :: rest, wsOut, hcov => by
    rcases coversD1C3_nonC3_step_sub (by intro _ _ _ _ _ _ _ h; cases h) hcov with ⟨ws', hsub1, hcov'⟩
    exact fun item hitem ↦ hsub1 item (coversD1C3_sub ns c4 sh3 rem3 hz4 fuel remCnt3 _ ws' wsOut hcov' item hitem)

private lemma coversD1C3_at (ns : NatSOS5) (c4 sh3 rem3 : Nat) (hz4 : Bool) (c3b : Nat)
    (hterm3_le : Nat.ble
      (Nat.mul ns.a3 (Nat.mul (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)))
                              (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)))))
      rem3 = true) :
    ∀ (fuel remCnt3 cur3 : Nat) (ws wsOut : List D1Work),
      coversD1C3 ns c4 sh3 rem3 hz4 fuel remCnt3 cur3 ws = some wsOut →
      cur3 ≤ c3b → c3b < cur3 + remCnt3 →
      (∃ lo3 k3 : Nat,
        D1Work.c3Range c4 sh3 rem3 hz4 lo3 k3 ∈ ws ∧
        lo3 ≤ c3b ∧ c3b < lo3 + k3) ∨
      (let lva3 := biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33))
       let rem2 := Nat.sub rem3 (Nat.mul ns.a3 (Nat.mul lva3 lva3))
       let hz3 := hz4 && Nat.beq c3b ZB
       let sh2 := biasMulAdd (biasMulAdd ZB ns.l23 c3b) ns.l24 c4
       ∃ (rad2 cnt2 lo2 : Nat) (wsSub ws' : List D1Work),
         (∀ item ∈ wsSub, item ∈ ws) ∧
         isqrtChecked (Nat.div rem2 ns.a2) = some rad2 ∧
         sosBoundsOpt rad2 ns.l22 sh2 hz3 = some (cnt2, lo2) ∧
         coversD1C2 c4 c3b sh2 rem2 hz3 cnt2 cnt2 lo2 wsSub = some ws')
  | _, 0, _, _, _, _, hlo, hhi => by omega
  | 0, _ + 1, _, _, _, hcov, _, _ => by cases hcov
  | fuel + 1, remCnt3 + 1, cur3, ws, wsOut, hcov, hlo, hhi => by
    by_cases hc3head : ∃ c4' sh3' rem3' hz4' lo3' k3 rest,
        ws = D1Work.c3Range c4' sh3' rem3' hz4' lo3' k3 :: rest
    · rcases hc3head with ⟨c4', sh3', rem3', hz4', lo3', k3, rest, rfl⟩
      rw [coversD1C3.eq_3] at hcov
      cases hcond : (Nat.beq c4' c4 && Nat.beq sh3' sh3 && Nat.beq rem3' rem3 &&
          Bool.beq hz4' hz4 && Nat.beq lo3' cur3 && Nat.ble 1 k3 && Nat.ble k3 (remCnt3 + 1))
      · rw [hcond, ite_false_eq] at hcov; cases hcov
      · rw [hcond, ite_true_eq] at hcov
        simp only [Bool.and_eq_true, nat_beq_iff, bool_beq_iff, nat_ble_iff] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk3_lo⟩, hk3_hi⟩
        by_cases hhit : c3b < lo3' + k3
        · exact Or.inl ⟨lo3', k3, List.mem_cons_self, hlo, hhit⟩
        · rcases coversD1C3_at ns c4' sh3' rem3' hz4' c3b hterm3_le fuel
              (Nat.sub (remCnt3 + 1) k3) (Nat.add lo3' k3) rest wsOut hcov
              (by simp only [nat_add_eq]; omega)
              (by simp only [nat_add_eq, nat_sub_eq]; omega) with
            ⟨lo3'', k3'', hmem, h1, h2⟩ | ⟨rad2, cnt2, lo2, wsSub, ws', hsub, hsq, hsb, hc2⟩
          · exact Or.inl ⟨lo3'', k3'', List.mem_cons_of_mem _ hmem, h1, h2⟩
          · exact Or.inr ⟨rad2, cnt2, lo2, wsSub, ws',
              fun item h ↦ List.mem_cons_of_mem _ (hsub item h), hsq, hsb, hc2⟩
    · have hnon : ∀ c4' sh3' rem3' hz4' lo3' k3 rest,
          ws = D1Work.c3Range c4' sh3' rem3' hz4' lo3' k3 :: rest → False :=
        fun c4' sh3' rem3' hz4' lo3' k3 rest heq ↦
          hc3head ⟨c4', sh3', rem3', hz4', lo3', k3, rest, heq⟩
      by_cases heq3 : c3b = cur3
      · subst heq3
        rw [coversD1C3.eq_4 ns c4 sh3 rem3 hz4 c3b ws fuel remCnt3 hnon] at hcov
        rw [hterm3_le, ite_true_eq] at hcov
        dsimp only at hcov
        cases hsq : isqrtChecked _ <;> rw [hsq] at hcov
        · cases hcov
        rename_i rad2
        dsimp only at hcov
        cases hsb : sosBoundsOpt _ _ _ _ <;> rw [hsb] at hcov
        · cases hcov
        rename_i bnd2
        rcases bnd2 with ⟨cnt2, lo2⟩
        dsimp only at hcov
        cases hc2 : coversD1C2 _ _ _ _ _ cnt2 cnt2 lo2 ws <;> rw [hc2] at hcov
        · cases hcov
        rename_i ws'
        exact Or.inr ⟨rad2, cnt2, lo2, ws, ws', fun _ h ↦ h, hsq, hsb, hc2⟩
      · rcases coversD1C3_nonC3_step_sub hnon hcov with ⟨ws', hsub1, hcov'⟩
        rcases coversD1C3_at ns c4 sh3 rem3 hz4 c3b hterm3_le fuel remCnt3 (Nat.add cur3 1)
            ws' wsOut hcov' (by simp only [nat_add_eq]; omega)
            (by simp only [nat_add_eq]; omega) with
          ⟨lo3'', k3'', hmem, h1, h2⟩ | ⟨rad2, cnt2, lo2, wsSub, ws'', hsub2, hsq, hsb, hc2⟩
        · exact Or.inl ⟨lo3'', k3'', hsub1 _ hmem, h1, h2⟩
        · exact Or.inr ⟨rad2, cnt2, lo2, wsSub, ws'',
            fun item h ↦ hsub1 item (hsub2 item h), hsq, hsb, hc2⟩

private lemma coversD1C4_at (ctx : CtxD1) (c4b : Nat)
    (hterm4_le : Nat.ble
      (Nat.mul ctx.ns.a4 (Nat.mul (Nat.mul (biasAbs c4b) ctx.ns.l44)
                                  (Nat.mul (biasAbs c4b) ctx.ns.l44)))
      ctx.rem0 = true) :
    ∀ (remCnt4 cur4 : Nat) (ws wsOut : List D1Work),
      coversD1C4 ctx remCnt4 cur4 ws = some wsOut →
      cur4 ≤ c4b → c4b < cur4 + remCnt4 →
      inZBSmall c4b = true ∧
      (let lva4 := Nat.mul (biasAbs c4b) ctx.ns.l44
       let rem3 := Nat.sub ctx.rem0 (Nat.mul ctx.ns.a4 (Nat.mul lva4 lva4))
       let hz4 := Nat.beq c4b ZB
       let sh3 := biasMulAdd ZB ctx.ns.l34 c4b
       ∃ (rad3 cnt3 lo3 : Nat) (wsSub ws' : List D1Work),
         (∀ item ∈ wsSub, item ∈ ws) ∧
         isqrtChecked (Nat.div rem3 ctx.ns.a3) = some rad3 ∧
         sosBoundsOpt rad3 ctx.ns.l33 sh3 hz4 = some (cnt3, lo3) ∧
         coversD1C3 ctx.ns c4b sh3 rem3 hz4 cnt3 cnt3 lo3 wsSub = some ws')
  | 0, _, _, _, _, hlo, hhi => by omega
  | remCnt4 + 1, cur4, ws, wsOut, hcov, hlo, hhi => by
    rw [coversD1C4.eq_2] at hcov
    cases hzb : inZBSmall cur4
    · rw [hzb, ite_neg_false] at hcov; cases hcov
    rw [hzb, ite_neg_true] at hcov
    simp only [] at hcov
    by_cases heq4 : c4b = cur4
    · subst heq4
      rw [hterm4_le, ite_true_eq] at hcov
      cases hsq : isqrtChecked _ <;> rw [hsq] at hcov
      · cases hcov
      rename_i rad3
      simp only [] at hcov
      cases hsb : sosBoundsOpt _ _ _ _ <;> rw [hsb] at hcov
      · cases hcov
      rename_i bnd3
      rcases bnd3 with ⟨cnt3, lo3⟩
      simp only [] at hcov
      cases hc3 : coversD1C3 _ _ _ _ _ cnt3 cnt3 lo3 ws <;> rw [hc3] at hcov
      · cases hcov
      rename_i ws'
      exact ⟨hzb, rad3, cnt3, lo3, ws, ws', fun _ h ↦ h, hsq, hsb, hc3⟩
    · have hstep_sub : ∃ ws' : List D1Work,
          (∀ item ∈ ws', item ∈ ws) ∧
          coversD1C4 ctx remCnt4 (Nat.add cur4 1) ws' = some wsOut := by
        cases hble : Nat.ble
            (Nat.mul ctx.ns.a4 (Nat.mul (Nat.mul (biasAbs cur4) ctx.ns.l44)
                                        (Nat.mul (biasAbs cur4) ctx.ns.l44)))
            ctx.rem0
        · rw [hble, ite_false_eq] at hcov; exact ⟨ws, fun _ h ↦ h, hcov⟩
        · rw [hble, ite_true_eq] at hcov
          cases hsq : isqrtChecked _ <;> rw [hsq] at hcov; · cases hcov
          simp only [] at hcov
          cases hsb : sosBoundsOpt _ _ _ _ <;> rw [hsb] at hcov; · cases hcov
          rename_i bnd3; rcases bnd3 with ⟨cnt3, lo3⟩; simp only [] at hcov
          cases hc3 : coversD1C3 _ _ _ _ _ cnt3 cnt3 lo3 ws <;> rw [hc3] at hcov; · cases hcov
          rename_i ws'; simp only [] at hcov
          exact ⟨ws', coversD1C3_sub _ _ _ _ _ cnt3 cnt3 lo3 ws ws' hc3, hcov⟩
      rcases hstep_sub with ⟨ws', hsub1, hcov'⟩
      rcases coversD1C4_at ctx c4b hterm4_le remCnt4 (Nat.add cur4 1) ws' wsOut hcov'
          (by simp only [nat_add_eq]; omega) (by simp only [nat_add_eq]; omega) with
        ⟨hzb4, rad3, cnt3, lo3, wsSub, ws'', hsub2, hsq, hsb, hc3⟩
      exact ⟨hzb4, rad3, cnt3, lo3, wsSub, ws'',
        fun item h ↦ hsub1 item (hsub2 item h), hsq, hsb, hc3⟩

private lemma d1_maxQ_bound {B : Mat5x6} {dG : Nat} {adj : Mat5x5} {b0 : Ball5}
    (hg : ValidGram 5 B.toMat (gram5 B).toMat adj.toMat (dG : ℤ))
    (hb0 : checkBall5 B dG adj b0 = true)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 5) ℤ}
    {R : Matrix (Fin 5) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {c : Fin 5 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hmin : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    (hnum : 1 ≤ dG * 37 * b0.rden) (hden : 1 ≤ 36 * b0.rnum) :
    qNat ≤ (dG * 37 * b0.rden - 1) / (36 * b0.rnum) := by
  by_contra hgt
  push Not at hgt
  have hmul := mul_le_of_div_pred_lt hnum hden hgt
  rcases checkBall5_sound hg hb0 with ⟨_, hrden, hb_cols⟩
  let θ : Fin 5 → ℝ :=
    ![(b0.th0 : ℝ) / 1024, (b0.th1 : ℝ) / 1024, (b0.th2 : ℝ) / 1024,
      (b0.th3 : ℝ) / 1024, (b0.th4 : ℝ) / 1024]
  rcases hg.exists_approx_d5 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq hmin θ with
    ⟨φ, z, _, hη_bd⟩
  apply hno_pt
  apply exists_fifth_point_of_col_bounds hu θ φ z
  apply hb_cols
  have hhalf : distInt (vecIntToReal c ⬝ᵥ θ) ≤ 1 / 2 := distInt_le_half _
  have hnn : 0 ≤ distInt (vecIntToReal c ⬝ᵥ θ) := by
    rcases exists_abs_sub_int_eq_distInt (vecIntToReal c ⬝ᵥ θ) with ⟨k, hk⟩
    rw [← hk]; exact abs_nonneg _
  have hsq : (distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 + 7 / 9 ≤ 37 / 36 := by nlinarith
  have hdGR_nn : (0 : ℝ) ≤ (dG : ℝ) / (qNat : ℝ) := by positivity
  have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
  have hrdenR : (0 : ℝ) < (b0.rden : ℝ) := by exact_mod_cast hrden
  have hmulR : (dG : ℝ) * 37 * (b0.rden : ℝ) ≤ (qNat : ℝ) * (36 * (b0.rnum : ℝ)) := by
    exact_mod_cast hmul
  have hcap : (37 / 36) * ((dG : ℝ) / (qNat : ℝ)) ≤ (b0.rnum : ℝ) / (b0.rden : ℝ) := by
    rw [le_div_iff₀ hrdenR]
    have hpos_f : (0 : ℝ) < 36 * (qNat : ℝ) := by positivity
    apply le_of_mul_le_mul_right _ hpos_f
    have h1 : (37 / 36) * ((dG : ℝ) / (qNat : ℝ)) * (b0.rden : ℝ) * (36 * (qNat : ℝ)) =
        (dG : ℝ) * 37 * (b0.rden : ℝ) := by
      field_simp [ne_of_gt hqR]
    linarith
  calc
    _ ≤ ((distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 + 7 / 9) * ((dG : ℝ) / (qNat : ℝ)) := by
          simpa using hη_bd
    _ ≤ (37 / 36) * ((dG : ℝ) / (qNat : ℝ)) := mul_le_mul_of_nonneg_right hsq hdGR_nn
    _ ≤ (b0.rnum : ℝ) / (b0.rden : ℝ) := hcap

private lemma sos5_rem_bounds {rem0 T0 T1 T2 T3 T4 Sq : Nat}
    (hle : Sq ≤ rem0) (hsum : T0 + T1 + T2 + T3 + T4 = Sq) :
    T4 ≤ rem0 ∧
    T3 ≤ Nat.sub rem0 T4 ∧
    T2 ≤ Nat.sub (Nat.sub rem0 T4) T3 ∧
    T1 ≤ Nat.sub (Nat.sub (Nat.sub rem0 T4) T3) T2 ∧
    T0 ≤ Nat.sub (Nat.sub (Nat.sub (Nat.sub rem0 T4) T3) T2) T1 ∧
    Nat.sub rem0 (Nat.sub (Nat.sub (Nat.sub (Nat.sub (Nat.sub rem0 T4) T3) T2) T1) T0) = Sq := by
  simp only [nat_sub_eq]; omega

private lemma sixTorus_d1_leaf_sound
    (hD2 : ∀ idx < 634, NodeD2Verified sixTorusD3MinTree (sixTorusD2Tree.getD idx dfltNodeD2))
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {B : Mat5x6} {dG minQ maxQ rem0 : Nat} {adj : Mat5x5}
    {bm5 bmQ bzb vjMB : Mat5x6Cols} {w0 w1 w2 w3 w4 w5 : Nat}
    {ns : NatSOS5} {balls : List Ball5}
    (hg : ValidGram 5 B.toMat (gram5 B).toMat adj.toMat (dG : ℤ))
    (hcols : Col5Spec B.toMat adj.toMat bm5 bmQ bzb vjMB ![w0, w1, w2, w3, w4, w5])
    (hballs : ∀ b ∈ balls, checkBall5 B dG adj b = true)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 5) ℤ}
    {R : Matrix (Fin 5) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    {c : Fin 5 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_ge1 : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hmin₀ : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    (hminQ_le : minQ ≤ qNat) (hmaxQ_ge : qNat ≤ maxQ)
    (hS_pos : 1 ≤ ns.S)
    {c0b c1b c2b c3b c4b sh0 rem_last T0 : Nat} {hz1 : Bool}
    (hc0 : inZBSmall c0b = true ∧ zbToInt c0b = c 0)
    (hc1 : inZBSmall c1b = true ∧ zbToInt c1b = c 1)
    (hc2 : inZBSmall c2b = true ∧ zbToInt c2b = c 2)
    (hc3 : inZBSmall c3b = true ∧ zbToInt c3b = c 3)
    (hc4 : inZBSmall c4b = true ∧ zbToInt c4b = c 4)
    (hT0_val : Nat.mul ns.a0
      (Nat.mul (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)))
               (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)))) = T0)
    (hT0_le : T0 ≤ rem_last)
    (hnumQ_eq : Nat.sub rem0 (Nat.sub rem_last T0) = ns.S * qNat)
    (hhz1_pos : hz1 = true → 0 < c 0)
    {es0In es0Mid : List Nat}
    (hstep0 : sos5Loop0 sixTorusD2MinTree
      ⟨dG, minQ, maxQ, rem0, bm5, bmQ, bzb, vjMB, w0, w1, w2, w3, w4, w5, ns,
        balls.map fun b => FastBall5.mk b.th0 b.th1 b.th2 b.th3 b.th4
          (1048576 * (9 * b.rnum)) (9 * dG * b.rden) (1048576 * (7 * dG * b.rden))⟩
      sh0 c1b c2b c3b c4b rem_last hz1 1 c0b es0In = .ok es0Mid) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  let fbsD1 := balls.map fun b =>
    FastBall5.mk b.th0 b.th1 b.th2 b.th3 b.th4
      (1048576 * (9 * b.rnum)) (9 * dG * b.rden) (1048576 * (7 * dG * b.rden))
  unfold sos5Loop0 at hstep0
  dsimp (config := { zeta := false }) only at hstep0
  extract_lets lv_b0 lva0 at hstep0
  replace hstep0 := forceNat_stepL hstep0; rcases hstep0 with ⟨term0, hterm0_def, hstep0⟩
  extract_lets numQ0 res0 at hstep0
  cases hres0 : res0 <;> rw [hres0] at hstep0
  · cases hstep0
  rename_i es0Res
  clear hstep0
  dsimp (config := { zeta := false }) only [res0] at hres0
  have hterm0_eq : term0 = T0 := by
    rw [← hterm0_def]; dsimp only [lva0, lv_b0]; exact hT0_val
  simp only [numQ0, hterm0_eq] at hres0
  rw [nat_ble_iff.mpr hT0_le, ite_true_eq] at hres0
  have hnot_zero : (hz1 && Nat.beq c0b ZB) = false := by
    by_contra htr
    have ht := Bool.eq_true_of_not_eq_false htr
    rw [Bool.and_eq_true, nat_beq_iff] at ht
    have hpos := hhz1_pos ht.1
    rw [← hc0.2, ht.2, zbToInt_ZB] at hpos; omega
  rw [hnot_zero, ite_false_eq] at hres0
  cases hgcd : gcd5Opt (biasAbs c0b) (biasAbs c1b) (biasAbs c2b) (biasAbs c3b) (biasAbs c4b) <;>
    rw [hgcd] at hres0
  · cases hres0
  rename_i g5
  dsimp (config := { zeta := false }) only at hres0
  have hg5_1 : g5 = 1 :=
    gcd5Opt_eq_one_of_primitive hc_prim hc0.2 hc1.2 hc2.2 hc3.2 hc4.2 hgcd
  rw [hg5_1, (by rfl : Nat.beq 1 1 = true), ite_neg_true] at hres0
  have hmodS : Nat.beq (Nat.mod (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S) 0 = true := by
    rw [hnumQ_eq, nat_mod_eq, Nat.mul_mod_right]; rfl
  change (if (!Nat.beq (Nat.mod (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S) 0) = true
    then StepL.fail else _) = _ at hres0
  rw [hmodS, ite_neg_true] at hres0
  replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨qNat', hqNat'_def, hres0⟩
  have hqNat'_eq : qNat' = qNat := by
    change Nat.div (Nat.sub rem0 (Nat.sub rem_last T0)) ns.S = qNat' at hqNat'_def
    rw [← hqNat'_def, hnumQ_eq, nat_div_eq]; exact Nat.mul_div_right qNat hS_pos
  rw [hqNat'_eq] at hres0
  have hq_range : (Nat.ble minQ qNat && Nat.ble qNat maxQ) = true := by
    rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff]; exact ⟨hminQ_le, hmaxQ_ge⟩
  rw [hq_range, ite_neg_true] at hres0
  cases hkill : killedByBalls5 (Nat.mod c0b 1024) (Nat.mod c1b 1024) (Nat.mod c2b 1024)
      (Nat.mod c3b 1024) (Nat.mod c4b 1024) qNat fbsD1
  · rw [hkill, ite_false_eq] at hres0
    cases hpi : piC5Mat bm5 (Nat.mod c0b 5) (Nat.mod c1b 5) (Nat.mod c2b 5)
        (Nat.mod c3b 5) (Nat.mod c4b 5) <;> rw [hpi] at hres0
    · cases hres0
    rename_i m4
    dsimp (config := { zeta := false }) only at hres0
    rcases piC5Mat_eq_some_spec (bm5_toZMod5_of_col5Spec hcols) hAc (hu ▸ hind)
      (zb_mod5_lt_and_cast hc0.2) (zb_mod5_lt_and_cast hc1.2)
      (zb_mod5_lt_and_cast hc2.2) (zb_mod5_lt_and_cast hc3.2)
      (zb_mod5_lt_and_cast hc4.2) hpi with
      ⟨_, A4, _, hind4⟩
    have hadm4 : isAdmMod5_4x6 m4 = true := isAdmMod5_4x6_of_colsPairwiseIndep hind4
    rw [hadm4, ite_neg_true] at hres0
    cases es0In <;> [cases hres0; skip]
    rename_i e certRest
    dsimp (config := { zeta := false }) only at hres0
    replace hres0 := forceNat_stepL hres0; rcases hres0 with ⟨pay, _, hres0⟩
    cases htag0 : Nat.beq (Nat.mod e 4) 0
    · rw [htag0, ite_false_eq] at hres0
      cases htag1 : Nat.beq (Nat.mod e 4) 1
      · rw [htag1, ite_false_eq] at hres0
        cases htag2 : Nat.beq (Nat.mod e 4) 2
        · rw [htag2, ite_false_eq, ite_false_eq] at hres0; cases hres0
        · rw [htag2, ite_true_eq] at hres0
          cases hedge : checkActiveEdge12 sixTorusD2MinTree dG bzb vjMB
              c0b c1b c2b c3b c4b qNat pay
          · rw [hedge, ite_false_eq] at hres0; cases hres0
          · exact checkActiveEdge12_sound hD2 hD3 hg hcols hu hAR hind hno_pt hc_prim hq_ge1
              hAc hq_eq hmin₀ hc0 hc1 hc2 hc3 hc4 hedge
      · rw [htag1, ite_true_eq] at hres0
        cases hlift : checkLiftedBall5 bmQ vjMB w0 w1 w2 w3 w4 w5
            c0b c1b c2b c3b c4b qNat pay
        · rw [hlift, ite_false_eq] at hres0; cases hres0
        · exact False.elim (hno_pt (checkLiftedBall5_sound hg hcols hu hAR hc_prim hq_ge1
            hAc hq_eq hmin₀ hc0 hc1 hc2 hc3 hc4 hlift))
    · rw [htag0, ite_true_eq, noValidQ4Mod5_eq_false_of_colsPairwiseIndep hind4,
          ite_false_eq] at hres0
      cases hres0
  · exact False.elim (hno_pt (killedByBalls5_sound hg hu hAR hc_prim hq_ge1 hAc hq_eq hmin₀
      hc0 hc1 hc2 hc3 hc4 hballs hkill))

private theorem sixTorus_d1_node_sound
    (hD2 : ∀ idx < 634, NodeD2Verified sixTorusD3MinTree (sixTorusD2Tree.getD idx dfltNodeD2))
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {nd : NodeD1} (hver : NodeD1Verified sixTorusD2MinTree nd)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 5) ℤ}
    {R : Matrix (Fin 5) (Fin 2) ℤ} (hu : u = A * nd.B.toMat) (hAR : A * R = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j))
    (hBh : nd.B.toMat *ᵥ nd.h1.toFin = 0)
    (hsh : nd.s1.toFin ⬝ᵥ nd.h1.toFin = 1)
    (hBW : nd.B.toMat * nd.W1.toMat = 1)
    (hWB : nd.W1.toMat * nd.B.toMat +
      Matrix.of (fun p q : Fin 6 ↦ nd.h1.toFin p * nd.s1.toFin q) = 1)
    (hmin_parent : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 →
      3 * (nd.h1.toFin ⬝ᵥ nd.h1.toFin) * (nd.h1.toFin ⬝ᵥ nd.h1.toFin) ≤
        4 * (c' ⬝ᵥ (nd.adj.toMat *ᵥ c'))) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  rcases hver with ⟨balls, sos, ctx, slices, hmeta, hslices⟩
  unfold checkD1NodeMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  rcases hmeta with ⟨⟨⟨hgi, hsos⟩, hba⟩, hrest⟩
  rcases checkGramInv5_spec hgi with ⟨hdG_ge1, hdetG, hGadj, hadjG, hadjSym⟩
  have hg : ValidGram 5 nd.B.toMat (gram5 nd.B).toMat nd.adj.toMat (nd.dG : ℤ) :=
    ⟨gram5_toMat nd.B, by omega, hdetG, hGadj, hadjG, hadjSym⟩
  have hballs : ∀ b ∈ balls, checkBall5 nd.B nd.dG nd.adj b = true := List.all_eq_true.mp hba
  cases hctx : buildCtxD1 nd balls sos <;> rw [hctx] at hrest
  · cases hrest
  rename_i built
  dsimp (config := { zeta := false }) only at hrest
  rw [Bool.and_eq_true] at hrest
  rcases hrest with ⟨heq_ctx, hcov_part⟩
  have hbuilt_eq : built = ctx := checkCtxD1Eq_eq heq_ctx
  subst hbuilt_eq
  unfold buildCtxD1 at hctx
  cases hballs_case : balls <;> rw [hballs_case] at hctx
  · cases hctx
  rename_i b0 bsRest
  cases hns : toNatSOS5 sos <;> rw [hns] at hctx
  · cases hctx
  rename_i ns
  cases hcols_opt : buildMat5x6Cols nd.B nd.adj <;> rw [hcols_opt] at hctx
  · cases hctx
  rename_i colsTuple
  rcases colsTuple with ⟨bm5, bmQ, bzb, vjMB, ⟨w0, w1, w2, w3, w4, w5⟩⟩
  dsimp only at hctx
  cases hnhi : (!Nat.ble 1 (nd.dG * 37 * b0.rden) || !Nat.ble 1 (36 * b0.rnum))
  · rw [hnhi, ite_false_eq] at hctx
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_iff] at hnhi
    injection hctx with hctx_eq
    have hcols := buildMat5x6Cols_spec hcols_opt
    let m1 : Nat :=
      nd.h1.a0.natAbs * nd.h1.a0.natAbs + nd.h1.a1.natAbs * nd.h1.a1.natAbs +
      nd.h1.a2.natAbs * nd.h1.a2.natAbs + nd.h1.a3.natAbs * nd.h1.a3.natAbs +
      nd.h1.a4.natAbs * nd.h1.a4.natAbs + nd.h1.a5.natAbs * nd.h1.a5.natAbs
    have hm1_cast : (m1 : ℤ) = nd.h1.toFin ⬝ᵥ nd.h1.toFin := by
      dsimp [m1]
      simp only [dotProduct, Fin.sum_univ_six, Vec6.toFin]
      push_cast; simp only [← sq, sq_abs]
    have hdG_eq_m1 : (nd.dG : ℤ) = (m1 : ℤ) := by
      have hdet1 := det_unimodular_split_gram hBh hsh hBW hWB
        (one_ne_zero : (1 : ℤ) ≠ 0) Matrix.det_one
        (by rw [Matrix.mul_one, one_smul] :
          (1 : Matrix (Fin 6) (Fin 6) ℤ) * 1 = (1 : ℤ) • 1)
      rw [Matrix.mul_one, ← gram5_toMat, hdetG, Matrix.one_mulVec, ← hm1_cast] at hdet1
      exact hdet1
    rcases hg.exists_shortest_primitive_kernel (by omega) hAR with
      ⟨c₀, qNat, hq_ge1, hc₀_prim, hAc₀, hq₀_eq, hmin₀⟩
    have hex_norm : ∃ c : Fin 5 → ℤ,
        LexPos5 c ∧ IsPrimitiveIntVec c ∧ A *ᵥ c = 0 ∧
        c ⬝ᵥ (nd.adj.toMat *ᵥ c) = (qNat : ℤ) := by
      rcases lexPos5_or_neg hc₀_prim.1 with hpos | hneg
      · exact ⟨c₀, hpos, hc₀_prim, hAc₀, hq₀_eq⟩
      · refine ⟨-c₀, hneg, isPrimitiveIntVec_neg hc₀_prim,
          by rw [Matrix.mulVec_neg, hAc₀, neg_zero], ?_⟩
        rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hq₀_eq]
    rcases hex_norm with ⟨c, hlex, hc_prim, hAc, hq_eq⟩
    have hminQ_le : built.minQ ≤ qNat := by
      have h1 := hmin_parent c hc_prim.1 hAc
      rw [hq_eq, ← hm1_cast, ← hdG_eq_m1] at h1
      have h1N : 3 * nd.dG * nd.dG ≤ 4 * qNat := by exact_mod_cast h1
      have hdG_m1_nat : m1 = nd.dG := (Int.ofNat.inj hdG_eq_m1).symm
      rw [← hctx_eq]; dsimp only
      change Nat.div (Nat.add (3 * nd.dG * m1) 3) 4 ≤ qNat
      rw [hdG_m1_nat]
      simp only [nat_div_eq, nat_add_eq]
      exact div_ceil_le_of_mul_le (by decide : 1 ≤ 4) h1N
    have hmaxQ_ge : qNat ≤ built.maxQ := by
      have hb0_ok : checkBall5 nd.B nd.dG nd.adj b0 = true :=
        hballs b0 (by rw [hballs_case]; exact List.mem_cons_self)
      rw [← hctx_eq]; dsimp only
      simp only [nat_div_eq, nat_sub_eq]
      exact d1_maxQ_bound hg hb0_ok hu hAR hno_pt hc_prim hq_ge1 hAc hq_eq hmin₀
        hnhi.1 hnhi.2
    cases hpruned : Nat.ble (Nat.add built.maxQ 1) built.minQ
    · rw [hpruned, ite_false_eq, Bool.and_eq_true] at hcov_part
      rcases hcov_part with ⟨_, hcov4_match⟩
      cases hsq4 : isqrtChecked (Nat.div built.rem0 built.ns.a4) <;> rw [hsq4] at hcov4_match
      · cases hcov4_match
      rename_i rad4
      dsimp only at hcov4_match
      cases hcov4 : coversD1C4 built (Nat.add (Nat.div rad4 built.ns.l44) 1) ZB slices.flatten <;>
        rw [hcov4] at hcov4_match
      · cases hcov4_match
      rename_i wsRem4
      clear hcov4_match
      have hns_eq : built.ns = ns := by rw [← hctx_eq]
      have hrem0_eq : built.rem0 = ns.S * built.maxQ := by rw [← hctx_eq]
      rcases checkSOS5_spec hsos with ⟨hS_pos, halpha_ge1, hLdiag, hLtri, hsos_id⟩
      rcases toNatSOS5_eq_some hLdiag hns with
        ⟨hS_eq, ha0_eq, ha1_eq, ha2_eq, ha3_eq, ha4_eq,
         hl00_s, hl11_s, hl22_s, hl33_s, hl44_s,
         hl01_s, hl02_s, hl03_s, hl04_s,
         hl12_s, hl13_s, hl14_s, hl23_s, hl24_s, hl34_s⟩
      let L0 : ℤ := (ns.l00 : ℤ) * c 0 +
        (zbToInt ns.l01 * c 1 + zbToInt ns.l02 * c 2 + zbToInt ns.l03 * c 3 + zbToInt ns.l04 * c 4)
      let L1 : ℤ := (ns.l11 : ℤ) * c 1 +
        (zbToInt ns.l12 * c 2 + zbToInt ns.l13 * c 3 + zbToInt ns.l14 * c 4)
      let L2 : ℤ := (ns.l22 : ℤ) * c 2 + (zbToInt ns.l23 * c 3 + zbToInt ns.l24 * c 4)
      let L3 : ℤ := (ns.l33 : ℤ) * c 3 + zbToInt ns.l34 * c 4
      let L4 : ℤ := (ns.l44 : ℤ) * c 4
      let T0 : ℕ := ns.a0 * (L0.natAbs * L0.natAbs)
      let T1 : ℕ := ns.a1 * (L1.natAbs * L1.natAbs)
      let T2 : ℕ := ns.a2 * (L2.natAbs * L2.natAbs)
      let T3 : ℕ := ns.a3 * (L3.natAbs * L3.natAbs)
      let T4 : ℕ := ns.a4 * (L4.natAbs * L4.natAbs)
      have hSOS_nat : T0 + T1 + T2 + T3 + T4 = ns.S * qNat := by
        have hid := hsos_id c
        rw [hq_eq, Fin.sum_univ_five] at hid
        have hr0 : (sos.L.toMat 0) ⬝ᵥ c = L0 := by
          simp [L0, dotProduct, Fin.sum_univ_five,
            ← hl00_s.2.2, ← hl01_s.2, ← hl02_s.2, ← hl03_s.2, ← hl04_s.2]; ring
        have hr1 : (sos.L.toMat 1) ⬝ᵥ c = L1 := by
          have h10 := hLtri 1 0 (by decide)
          simp [L1, dotProduct, Fin.sum_univ_five, h10,
            ← hl11_s.2.2, ← hl12_s.2, ← hl13_s.2, ← hl14_s.2]; ring
        have hr2 : (sos.L.toMat 2) ⬝ᵥ c = L2 := by
          have h20 := hLtri 2 0 (by decide); have h21 := hLtri 2 1 (by decide)
          simp [L2, dotProduct, Fin.sum_univ_five, h20, h21,
            ← hl22_s.2.2, ← hl23_s.2, ← hl24_s.2]; ring
        have hr3 : (sos.L.toMat 3) ⬝ᵥ c = L3 := by
          have h30 := hLtri 3 0 (by decide); have h31 := hLtri 3 1 (by decide)
          have h32 := hLtri 3 2 (by decide)
          simp [L3, dotProduct, Fin.sum_univ_five, h30, h31, h32, ← hl33_s.2.2, ← hl34_s.2]
        have hr4 : (sos.L.toMat 4) ⬝ᵥ c = L4 := by
          have h40 := hLtri 4 0 (by decide); have h41 := hLtri 4 1 (by decide)
          have h42 := hLtri 4 2 (by decide); have h43 := hLtri 4 3 (by decide)
          simp [L4, dotProduct, Fin.sum_univ_five, h40, h41, h42, h43, ← hl44_s.2.2]
        rw [hr0, hr1, hr2, hr3, hr4] at hid
        dsimp [SOS5.alpha] at hid
        rw [← hS_eq, ← ha0_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq, ← ha4_eq] at hid
        have hsqZ : ∀ (a : ℕ) (L : ℤ), (a : ℤ) * L ^ 2 = ((a * (L.natAbs * L.natAbs) : ℕ) : ℤ) := by
          intro a L; push_cast; rw [← sq, sq_abs]
        rw [hsqZ, hsqZ, hsqZ, hsqZ, hsqZ] at hid
        exact_mod_cast hid.symm
      have hSq_le_rem0 : ns.S * qNat ≤ built.rem0 := by
        rw [hrem0_eq]; exact Nat.mul_le_mul_left ns.S hmaxQ_ge
      rcases sos5_rem_bounds hSq_le_rem0 hSOS_nat with
        ⟨hT4_le, hT3_le, hT2_le, hT1_le, hT0_le, hnumQ_raw⟩
      clear hSOS_nat hSq_le_rem0
      have ha4_ge1 : 1 ≤ ns.a4 := by rw [ha4_eq]; simpa [SOS5.alpha] using halpha_ge1 4
      have ha3_ge1 : 1 ≤ ns.a3 := by rw [ha3_eq]; simpa [SOS5.alpha] using halpha_ge1 3
      have ha2_ge1 : 1 ≤ ns.a2 := by rw [ha2_eq]; simpa [SOS5.alpha] using halpha_ge1 2
      have ha1_ge1 : 1 ≤ ns.a1 := by rw [ha1_eq]; simpa [SOS5.alpha] using halpha_ge1 1
      have ha0_ge1 : 1 ≤ ns.a0 := by rw [ha0_eq]; simpa [SOS5.alpha] using halpha_ge1 0
      -- Step `c4`:
      have hsq4' : isqrtChecked (Nat.div built.rem0 ns.a4) = some rad4 := by
        rwa [hns_eq] at hsq4
      have hL4_abs : |L4| ≤ (rad4 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha4_ge1 hT4_le hsq4'
      rcases outer_coord_in_range hl44_s.1 hlex.1 hL4_abs with ⟨c4b, hc4b_int, hc4b_lo, hc4b_hi⟩
      have hterm4_val_ns :
          Nat.mul ns.a4 (Nat.mul (Nat.mul (biasAbs c4b) ns.l44)
                                 (Nat.mul (biasAbs c4b) ns.l44)) = T4 := by
        simp only [nat_mul_eq, biasAbs_eq_natAbs hc4b_int]
        have hL4_nat : L4.natAbs = (c 4).natAbs * ns.l44 := by
          dsimp [L4]; rw [Int.natAbs_mul, Int.natAbs_natCast]; ring
        dsimp [T4]; rw [hL4_nat]
      have hterm4_val :
          Nat.mul built.ns.a4 (Nat.mul (Nat.mul (biasAbs c4b) built.ns.l44)
                                       (Nat.mul (biasAbs c4b) built.ns.l44)) = T4 := by
        rw [hns_eq]; exact hterm4_val_ns
      have hterm4_le : Nat.ble
          (Nat.mul built.ns.a4 (Nat.mul (Nat.mul (biasAbs c4b) built.ns.l44)
                                        (Nat.mul (biasAbs c4b) built.ns.l44)))
          built.rem0 = true := by
        rw [hterm4_val, nat_ble_iff]; exact hT4_le
      have hc4_cnt : c4b < ZB + Nat.add (Nat.div rad4 built.ns.l44) 1 := by
        rw [hns_eq]; simpa only [nat_add_eq, nat_div_eq] using hc4b_hi
      rcases coversD1C4_at built c4b hterm4_le
          (Nat.add (Nat.div rad4 built.ns.l44) 1) ZB slices.flatten wsRem4
          hcov4 hc4b_lo hc4_cnt with
        ⟨hzb4, rad3, cnt3, lo3, wsSub4, ws'4, hsub4, hsq3, hsb3, hcov3⟩
      clear hcov4
      rw [hns_eq] at hsq3 hsb3 hcov3
      let rem3 : Nat := Nat.sub built.rem0 T4
      have hrem3_def : Nat.sub built.rem0
          (Nat.mul ns.a4 (Nat.mul (Nat.mul (biasAbs c4b) ns.l44)
                                  (Nat.mul (biasAbs c4b) ns.l44))) = rem3 := by
        rw [hterm4_val_ns]
      rw [hrem3_def] at hsq3 hcov3
      let hz4 : Bool := Nat.beq c4b ZB
      let sh3 : Nat := biasMulAdd ZB ns.l34 c4b
      change sosBoundsOpt rad3 ns.l33 sh3 hz4 = some (cnt3, lo3) at hsb3
      change coversD1C3 ns c4b sh3 rem3 hz4 cnt3 cnt3 lo3 wsSub4 = some ws'4 at hcov3
      -- Step `c3`:
      have hsh3_eq : zbToInt sh3 = zbToInt ns.l34 * c 4 := by
        dsimp [sh3]
        rcases biasMulAdd_spec ZB ns.l34 c4b (by simp) (inZBSmall_spec hl34_s.1)
          (inZBSmall_spec hzb4) with ⟨he, _⟩
        rw [he, zbToInt_ZB, zero_add, hl34_s.2, hc4b_int]
      have hL3_abs : |L3| ≤ (rad3 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha3_ge1 hT3_le hsq3
      have hhz4_imp : hz4 = true → 0 ≤ c 3 := by
        intro hh
        have hc40 : c 4 = 0 := by rw [← hc4b_int, nat_beq_iff.mp hh, zbToInt_ZB]
        exact hlex.2.1 hc40
      rcases (sosBoundsOpt_eq_some hsb3).2.2.2.2 (c 3) (by dsimp [L3] at hL3_abs; rwa [hsh3_eq])
          hhz4_imp with ⟨c3b, hc3b_int, hzb3, hc3b_lo, hc3b_hi⟩
      have hsh3_shift : inZBShift sh3 = true := (sosBoundsOpt_eq_some hsb3).2.2.1
      have hterm3_val :
          Nat.mul ns.a3 (Nat.mul (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)))
                                 (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)))) =
            T3 := by
        have habs3 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)) =
            L3.natAbs := by
          have hZ := biasLinear_abs_spec hl33_s.2.1 hzb3 hsh3_shift
          rw [hc3b_int, hsh3_eq, ← Int.natCast_natAbs L3] at hZ
          exact_mod_cast hZ
        rw [habs3, nat_mul_eq, nat_mul_eq]
      have hterm3_le : Nat.ble
          (Nat.mul ns.a3 (Nat.mul (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)))
                                  (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l33 c3b) sh3) (Nat.mul ZB ns.l33)))))
          rem3 = true := by
        rw [hterm3_val, nat_ble_iff]; exact hT3_le
      let rem2 : Nat := Nat.sub rem3 T3
      let hz3 : Bool := hz4 && Nat.beq c3b ZB
      let sh2 : Nat := biasMulAdd (biasMulAdd ZB ns.l23 c3b) ns.l24 c4b
      have hsh2_eq : zbToInt sh2 = zbToInt ns.l23 * c 3 + zbToInt ns.l24 * c 4 := by
        dsimp [sh2]
        rcases biasMulAdd_spec ZB ns.l23 c3b (by simp) (inZBSmall_spec hl23_s.1)
          (inZBSmall_spec hzb3) with ⟨he1, hb1⟩
        simp only [zbToInt_ZB, abs_zero, zero_add] at he1 hb1
        rcases biasMulAdd_spec (biasMulAdd ZB ns.l23 c3b) ns.l24 c4b (le_trans hb1 (by decide))
          (inZBSmall_spec hl24_s.1) (inZBSmall_spec hzb4) with ⟨he2, _⟩
        rw [he2, he1, hl23_s.2, hl24_s.2, hc3b_int, hc4b_int]
      have hhz3_imp : hz3 = true → 0 ≤ c 2 := by
        intro hh
        dsimp [hz3, hz4] at hh
        rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at hh
        have hc40 : c 4 = 0 := by rw [← hc4b_int, hh.1, zbToInt_ZB]
        have hc30 : c 3 = 0 := by rw [← hc3b_int, hh.2, zbToInt_ZB]
        exact hlex.2.2.1 ⟨hc40, hc30⟩
      -- Both `c3Range` and `c2Range` work-items merge at `sos5Loop2 ... 1 c2b`:
      have hstep2_merge : ∃ (c2b : Nat) (es2In es2Mid : List Nat),
          zbToInt c2b = c 2 ∧ inZBSmall c2b = true ∧ inZBShift sh2 = true ∧
          sos5Loop2 sixTorusD2MinTree built sh2 c3b c4b rem2 hz3 1 c2b es2In = .ok es2Mid := by
        rcases coversD1C3_at ns c4b sh3 rem3 hz4 c3b hterm3_le cnt3 cnt3 lo3 wsSub4 ws'4
            hcov3 hc3b_lo hc3b_hi with
          ⟨lo3', k3, hmem_sub, hlo3', hhi3'⟩ |
          ⟨rad2, cnt2, lo2, wsSub3, ws'3, hsub3, hsq2, hsb2, hcov2⟩
        · have hmem_flat : D1Work.c3Range c4b sh3 rem3 hz4 lo3' k3 ∈ slices.flatten :=
            hsub4 _ hmem_sub
          rcases List.mem_flatten.mp hmem_flat with ⟨wsSlice, hwsSlice, hmem_slice⟩
          rcases hslices wsSlice hwsSlice with ⟨esSlice, hslice_ok⟩
          unfold checkD1WorkSlice at hslice_ok
          cases hrun : runD1WorkList sixTorusD2MinTree built wsSlice esSlice <;>
            rw [hrun] at hslice_ok
          · cases hslice_ok
          rename_i esSliceOut
          rcases runD1WorkList_mem_c3 sixTorusD2MinTree built c4b sh3 rem3 hz4 lo3' k3
              wsSlice esSlice esSliceOut hrun hmem_slice with ⟨es3LIn, es3LMid, hloop3⟩
          rcases sos5Loop3_at sixTorusD2MinTree built sh3 c4b rem3 hz4 k3 lo3' c3b
              es3LIn es3LMid hloop3 hlo3' hhi3' with ⟨es3In, es3Mid, hstep3⟩
          unfold sos5Loop3 at hstep3
          extract_lets ns3 lv_b3 lva3 at hstep3
          replace hstep3 := forceNat_stepL hstep3; rcases hstep3 with ⟨term3, hterm3_def, hstep3⟩
          extract_lets res3 at hstep3
          cases hres3 : res3 <;> rw [hres3] at hstep3
          · cases hstep3
          rename_i es3Res
          clear hstep3
          dsimp (config := { zeta := false }) only [res3] at hres3
          dsimp only [ns3] at hterm3_def hres3
          have hterm3_eq : term3 = T3 := by
            rw [← hterm3_def]
            dsimp only [lva3, lv_b3, ns3]
            rw [hns_eq]
            exact hterm3_val
          subst hterm3_eq
          rw [nat_ble_iff.mpr hT3_le, ite_true_eq] at hres3
          replace hres3 := forceNat_stepL hres3; rcases hres3 with ⟨rem2', hrem2'_def, hres3⟩
          have hrem2'_eq : rem2' = rem2 := hrem2'_def.symm
          subst hrem2'_eq
          cases hsq2 : isqrtChecked (Nat.div rem2 built.ns.a2) <;> rw [hsq2] at hres3
          · cases hres3
          rename_i rad2
          dsimp (config := { zeta := false }) only at hres3
          replace hres3 := forceNat_stepL hres3; rcases hres3 with ⟨s2_1, hs2_1_def, hres3⟩
          replace hres3 := forceNat_stepL hres3; rcases hres3 with ⟨sh2', hsh2'_def, hres3⟩
          have hsh2'_eq : sh2' = sh2 := by
            rw [← hsh2'_def, ← hs2_1_def, hns_eq]
          subst hsh2'_eq
          cases hsb2 : sosBoundsOpt rad2 built.ns.l22 sh2 hz3 <;> rw [hsb2] at hres3
          · cases hres3
          rename_i bnd2
          rcases bnd2 with ⟨cnt2, lo2⟩
          dsimp (config := { zeta := false }) only at hres3
          rw [hns_eq] at hsq2 hsb2
          have hL2_abs : |L2| ≤ (rad2 : ℤ) :=
            abs_le_of_mul_sq_le_isqrt ha2_ge1 hT2_le hsq2
          rcases (sosBoundsOpt_eq_some hsb2).2.2.2.2 (c 2)
              (by dsimp [L2] at hL2_abs; rwa [hsh2_eq]) hhz3_imp with
            ⟨c2b, hc2b_int, hzb2, hc2b_lo, hc2b_hi⟩
          rcases sos5Loop2_at sixTorusD2MinTree built sh2 c3b c4b rem2 hz3 cnt2 lo2 c2b
              es3In es3Res hres3 hc2b_lo hc2b_hi with ⟨es2In, es2Mid, hstep2⟩
          exact ⟨c2b, es2In, es2Mid, hc2b_int, hzb2, (sosBoundsOpt_eq_some hsb2).2.2.1, hstep2⟩
        · rw [hterm3_val] at hsq2 hcov2
          change isqrtChecked (Nat.div rem2 ns.a2) = some rad2 at hsq2
          change sosBoundsOpt rad2 ns.l22 sh2 hz3 = some (cnt2, lo2) at hsb2
          change coversD1C2 c4b c3b sh2 rem2 hz3 cnt2 cnt2 lo2 wsSub3 = some ws'3 at hcov2
          have hL2_abs : |L2| ≤ (rad2 : ℤ) :=
            abs_le_of_mul_sq_le_isqrt ha2_ge1 hT2_le hsq2
          rcases (sosBoundsOpt_eq_some hsb2).2.2.2.2 (c 2)
              (by dsimp [L2] at hL2_abs; rwa [hsh2_eq]) hhz3_imp with
            ⟨c2b, hc2b_int, hzb2, hc2b_lo, hc2b_hi⟩
          rcases coversD1C2_at c4b c3b sh2 rem2 hz3 c2b cnt2 cnt2 lo2 wsSub3 ws'3
              hcov2 hc2b_lo hc2b_hi with ⟨lo2', k2, hmem_sub2, hlo2', hhi2'⟩
          have hmem_flat : D1Work.c2Range c4b c3b sh2 rem2 hz3 lo2' k2 ∈ slices.flatten :=
            hsub4 _ (hsub3 _ hmem_sub2)
          rcases List.mem_flatten.mp hmem_flat with ⟨wsSlice, hwsSlice, hmem_slice⟩
          rcases hslices wsSlice hwsSlice with ⟨esSlice, hslice_ok⟩
          unfold checkD1WorkSlice at hslice_ok
          cases hrun : runD1WorkList sixTorusD2MinTree built wsSlice esSlice <;>
            rw [hrun] at hslice_ok
          · cases hslice_ok
          rename_i esSliceOut
          rcases runD1WorkList_mem_c2 sixTorusD2MinTree built c4b c3b sh2 rem2 hz3 lo2' k2
              wsSlice esSlice esSliceOut hrun hmem_slice with ⟨es2LIn, es2LMid, hloop2⟩
          rcases sos5Loop2_at sixTorusD2MinTree built sh2 c3b c4b rem2 hz3 k2 lo2' c2b
              es2LIn es2LMid hloop2 hlo2' hhi2' with ⟨es2In, es2Mid, hstep2⟩
          exact ⟨c2b, es2In, es2Mid, hc2b_int, hzb2, (sosBoundsOpt_eq_some hsb2).2.2.1, hstep2⟩
      clear hcov3
      rcases hstep2_merge with ⟨c2b, es2In, es2Mid, hc2b_int, hzb2, hsh2_shift, hstep2⟩
      -- Step `c2` (`sos5Loop2` -> `sos5Loop1`):
      unfold sos5Loop2 at hstep2
      extract_lets ns2 lv_b2 lva2 hz2 at hstep2
      replace hstep2 := forceNat_stepL hstep2; rcases hstep2 with ⟨term2, hterm2_def, hstep2⟩
      extract_lets res2 at hstep2
      cases hres2 : res2 <;> rw [hres2] at hstep2
      · cases hstep2
      rename_i es2Res
      clear hstep2
      dsimp (config := { zeta := false }) only [res2] at hres2
      dsimp only [ns2] at hterm2_def hres2
      have hterm2_eq : term2 = T2 := by
        rw [← hterm2_def]
        dsimp only [lva2, lv_b2, ns2]
        rw [hns_eq]
        have habs2 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l22 c2b) sh2) (Nat.mul ZB ns.l22)) =
            L2.natAbs := by
          have hZ := biasLinear_abs_spec hl22_s.2.1 hzb2 hsh2_shift
          rw [hc2b_int, hsh2_eq, ← Int.natCast_natAbs L2] at hZ
          exact_mod_cast hZ
        rw [habs2, nat_mul_eq, nat_mul_eq]
      subst hterm2_eq
      rw [nat_ble_iff.mpr hT2_le, ite_true_eq] at hres2
      replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨rem1, hrem1_def, hres2⟩
      rw [← hrem1_def] at hres2; clear hrem1_def
      let rem1 : Nat := Nat.sub rem2 T2
      cases hsq1 : isqrtChecked (Nat.div rem1 built.ns.a1) <;> rw [hsq1] at hres2
      · cases hres2
      rename_i rad1
      dsimp (config := { zeta := false }) only at hres2
      replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨s1_1, hs1_1_def, hres2⟩
      replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨s1_2, hs1_2_def, hres2⟩
      replace hres2 := forceNat_stepL hres2; rcases hres2 with ⟨sh1, hsh1_def, hres2⟩
      cases hsb1 : sosBoundsOpt rad1 built.ns.l11 sh1 hz2 <;> rw [hsb1] at hres2
      · cases hres2
      rename_i bnd1
      rcases bnd1 with ⟨cnt1, lo1⟩
      dsimp (config := { zeta := false }) only at hres2
      rw [hns_eq] at hsq1 hsb1 hs1_1_def hs1_2_def hsh1_def
      -- Step `c1` (`sos5Loop1` -> `sos5Loop0`):
      have hsh1_eq : zbToInt sh1 =
          zbToInt ns.l12 * c 2 + zbToInt ns.l13 * c 3 + zbToInt ns.l14 * c 4 := by
        rw [← hsh1_def, ← hs1_2_def, ← hs1_1_def]
        rcases biasMulAdd_spec ZB ns.l12 c2b (by simp) (inZBSmall_spec hl12_s.1)
          (inZBSmall_spec hzb2) with ⟨he1, hb1⟩
        simp only [zbToInt_ZB, abs_zero, zero_add] at he1 hb1
        rcases biasMulAdd_spec (biasMulAdd ZB ns.l12 c2b) ns.l13 c3b (le_trans hb1 (by decide))
          (inZBSmall_spec hl13_s.1) (inZBSmall_spec hzb3) with ⟨he2, hb2⟩
        have hb2' := le_trans hb2 (Int.add_le_add_right hb1 _)
        rcases biasMulAdd_spec (biasMulAdd (biasMulAdd ZB ns.l12 c2b) ns.l13 c3b) ns.l14 c4b
          (le_trans hb2' (by decide)) (inZBSmall_spec hl14_s.1) (inZBSmall_spec hzb4) with ⟨he3, _⟩
        rw [he3, he2, he1, hl12_s.2, hl13_s.2, hl14_s.2, hc2b_int, hc3b_int, hc4b_int]
      have hL1_abs : |L1| ≤ (rad1 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha1_ge1 hT1_le hsq1
      have hhz2_imp : hz2 = true → 0 ≤ c 1 := by
        intro hh
        dsimp [hz2, hz3, hz4] at hh
        simp only [Bool.and_eq_true, nat_beq_iff] at hh
        have hc40 : c 4 = 0 := by rw [← hc4b_int, hh.1.1, zbToInt_ZB]
        have hc30 : c 3 = 0 := by rw [← hc3b_int, hh.1.2, zbToInt_ZB]
        have hc20 : c 2 = 0 := by rw [← hc2b_int, hh.2, zbToInt_ZB]
        exact hlex.2.2.2.1 ⟨hc40, hc30, hc20⟩
      rcases (sosBoundsOpt_eq_some hsb1).2.2.2.2 (c 1) (by dsimp [L1] at hL1_abs; rwa [hsh1_eq])
          hhz2_imp with ⟨c1b, hc1b_int, hzb1, hc1b_lo, hc1b_hi⟩
      rcases sos5Loop1_at sixTorusD2MinTree built sh1 c2b c3b c4b rem1 hz2 cnt1 lo1 c1b
          es2In es2Res hres2 hc1b_lo hc1b_hi with ⟨es1In, es1Mid, hstep1⟩
      clear hres2
      unfold sos5Loop1 at hstep1
      extract_lets lv_b1 lva1 hz1 at hstep1
      replace hstep1 := forceNat_stepL hstep1; rcases hstep1 with ⟨term1, hterm1_def, hstep1⟩
      extract_lets res1 at hstep1
      cases hres1 : res1 <;> rw [hres1] at hstep1
      · cases hstep1
      rename_i es1Res
      clear hstep1
      dsimp (config := { zeta := false }) only [res1] at hres1
      dsimp only [ns2] at hterm1_def hres1
      have hsh1_shift : inZBShift sh1 = true := (sosBoundsOpt_eq_some hsb1).2.2.1
      have hterm1_eq : term1 = T1 := by
        rw [← hterm1_def]
        dsimp only [lva1, lv_b1, ns2]
        rw [hns_eq]
        have habs1 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l11 c1b) sh1) (Nat.mul ZB ns.l11)) =
            L1.natAbs := by
          have hZ := biasLinear_abs_spec hl11_s.2.1 hzb1 hsh1_shift
          rw [hc1b_int, hsh1_eq, ← Int.natCast_natAbs L1] at hZ
          exact_mod_cast hZ
        rw [habs1, nat_mul_eq, nat_mul_eq]
      subst hterm1_eq
      rw [nat_ble_iff.mpr hT1_le, ite_true_eq] at hres1
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨rem_last, hrem_last_def, hres1⟩
      rw [← hrem_last_def] at hres1; clear hrem_last_def
      let rem_last : Nat := Nat.sub rem1 T1
      cases hsq0 : isqrtChecked (Nat.div rem_last built.ns.a0) <;> rw [hsq0] at hres1
      · cases hres1
      rename_i rad0
      dsimp (config := { zeta := false }) only at hres1
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨s0_1, hs0_1_def, hres1⟩
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨s0_2, hs0_2_def, hres1⟩
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨s0_3, hs0_3_def, hres1⟩
      replace hres1 := forceNat_stepL hres1; rcases hres1 with ⟨sh0, hsh0_def, hres1⟩
      cases hsb0 : sosBoundsOpt rad0 built.ns.l00 sh0 hz1 <;> rw [hsb0] at hres1
      · cases hres1
      rename_i bnd0
      rcases bnd0 with ⟨cnt0, lo0⟩
      dsimp (config := { zeta := false }) only at hres1
      rw [hns_eq] at hsq0 hsb0 hs0_1_def hs0_2_def hs0_3_def hsh0_def
      -- Step `c0` (`sos5Loop0`):
      have hsh0_eq : zbToInt sh0 =
          zbToInt ns.l01 * c 1 + zbToInt ns.l02 * c 2 +
          zbToInt ns.l03 * c 3 + zbToInt ns.l04 * c 4 := by
        rw [← hsh0_def, ← hs0_3_def, ← hs0_2_def, ← hs0_1_def]
        rcases biasMulAdd_spec ZB ns.l01 c1b (by simp) (inZBSmall_spec hl01_s.1)
          (inZBSmall_spec hzb1) with ⟨he1, hb1⟩
        simp only [zbToInt_ZB, abs_zero, zero_add] at he1 hb1
        rcases biasMulAdd_spec (biasMulAdd ZB ns.l01 c1b) ns.l02 c2b (le_trans hb1 (by decide))
          (inZBSmall_spec hl02_s.1) (inZBSmall_spec hzb2) with ⟨he2, hb2⟩
        have hb2' := le_trans hb2 (Int.add_le_add_right hb1 _)
        rcases biasMulAdd_spec (biasMulAdd (biasMulAdd ZB ns.l01 c1b) ns.l02 c2b) ns.l03 c3b
          (le_trans hb2' (by decide)) (inZBSmall_spec hl03_s.1) (inZBSmall_spec hzb3) with ⟨he3, hb3⟩
        have hb3' := le_trans hb3 (Int.add_le_add_right hb2' _)
        rcases biasMulAdd_spec
          (biasMulAdd (biasMulAdd (biasMulAdd ZB ns.l01 c1b) ns.l02 c2b) ns.l03 c3b)
          ns.l04 c4b (le_trans hb3' (by decide)) (inZBSmall_spec hl04_s.1) (inZBSmall_spec hzb4) with ⟨he4, _⟩
        rw [he4, he3, he2, he1, hl01_s.2, hl02_s.2, hl03_s.2, hl04_s.2,
          hc1b_int, hc2b_int, hc3b_int, hc4b_int]
      have hL0_abs : |L0| ≤ (rad0 : ℤ) :=
        abs_le_of_mul_sq_le_isqrt ha0_ge1 hT0_le hsq0
      have hhz1_pos : hz1 = true → 0 < c 0 := by
        intro hh
        dsimp [hz1, hz2, hz3, hz4] at hh
        simp only [Bool.and_eq_true, nat_beq_iff] at hh
        have hc40 : c 4 = 0 := by rw [← hc4b_int, hh.1.1.1, zbToInt_ZB]
        have hc30 : c 3 = 0 := by rw [← hc3b_int, hh.1.1.2, zbToInt_ZB]
        have hc20 : c 2 = 0 := by rw [← hc2b_int, hh.1.2, zbToInt_ZB]
        have hc10 : c 1 = 0 := by rw [← hc1b_int, hh.2, zbToInt_ZB]
        exact hlex.2.2.2.2 ⟨hc40, hc30, hc20, hc10⟩
      rcases (sosBoundsOpt_eq_some hsb0).2.2.2.2 (c 0) (by dsimp [L0] at hL0_abs; rwa [hsh0_eq])
          (fun hh ↦ le_of_lt (hhz1_pos hh)) with ⟨c0b, hc0b_int, hzb0, hc0b_lo, hc0b_hi⟩
      rcases sos5Loop0_at sixTorusD2MinTree built sh0 c1b c2b c3b c4b rem_last hz1
          cnt0 lo0 c0b es1In es1Res hres1 hc0b_lo hc0b_hi with ⟨es0In, es0Mid, hstep0⟩
      clear hres1
      have hctx_eta : built = ⟨nd.dG, built.minQ, built.maxQ, built.rem0,
          bm5, bmQ, bzb, vjMB, w0, w1, w2, w3, w4, w5, ns,
          (b0 :: bsRest).map fun b => FastBall5.mk b.th0 b.th1 b.th2 b.th3 b.th4
            (1048576 * (9 * b.rnum)) (9 * nd.dG * b.rden) (1048576 * (7 * nd.dG * b.rden))⟩ := by
        rw [← hctx_eq]
      rw [hctx_eta] at hstep0
      have hsh0_shift : inZBShift sh0 = true := (sosBoundsOpt_eq_some hsb0).2.2.1
      have hT0_val : Nat.mul ns.a0
          (Nat.mul (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)))
                   (biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)))) = T0 := by
        have habs0 : biasAbs (Nat.sub (Nat.add (Nat.mul ns.l00 c0b) sh0) (Nat.mul ZB ns.l00)) =
            L0.natAbs := by
          have hZ := biasLinear_abs_spec hl00_s.2.1 hzb0 hsh0_shift
          rw [hc0b_int, hsh0_eq, ← Int.natCast_natAbs L0] at hZ
          exact_mod_cast hZ
        rw [habs0, nat_mul_eq, nat_mul_eq]
      exact sixTorus_d1_leaf_sound hD2 hD3 hg hcols (hballs_case ▸ hballs) hu hAR hind hno_pt
        hc_prim hq_ge1 hAc hq_eq hmin₀ hminQ_le hmaxQ_ge (hS_eq ▸ hS_pos)
        ⟨hzb0, hc0b_int⟩ ⟨hzb1, hc1b_int⟩ ⟨hzb2, hc2b_int⟩ ⟨hzb3, hc3b_int⟩ ⟨hzb4, hc4b_int⟩
        hT0_val hT0_le hnumQ_raw hhz1_pos hstep0
    · have hbad : built.maxQ + 1 ≤ built.minQ := by
        simpa only [nat_add_eq] using nat_ble_iff.mp hpruned
      omega
  · rw [hnhi, ite_true_eq] at hctx; cases hctx


/-! ### Section 7: Top-Level `d = 6 → 5 → 4 → 3 → 2` KZ Ellipsoid DAG Classification Theorem -/

/-- Main modular soundness theorem for the `6 → 5 → 4 → 3 → 2` Korkine–Zolotarev ellipsoid DAG:
given verified certificate tables `hD1`, `hD2`, `hD3`, every right-invertible `2 × 6` integer
generator matrix `u` whose mod-`5` reduction has pairwise non-proportional columns and whose
generated `2`-subtorus avoids the loneliness-`1/5` box is a signed coordinate permutation of
`g2Subtorus`. -/
theorem sixTorus_kz_dag_main_of_certs
    (hD1 : ∀ idx < 24, NodeD1Verified sixTorusD2MinTree (sixTorusD1Tree.getD idx dfltNodeD1))
    (hD2 : ∀ idx < 634, NodeD2Verified sixTorusD3MinTree (sixTorusD2Tree.getD idx dfltNodeD2))
    (hD3 : ∀ idx < 2046, NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3))
    {u : Matrix (Fin 2) (Fin 6) ℤ} {R_u : Matrix (Fin 6) (Fin 2) ℤ}
    (hR_inv : u * R_u = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus := by
  rcases allDepth0Roots_complete hR_inv hind hno_pt with
    ⟨u', R', h, hh_mem, hperm_u, hR'_inv, hind', hno_pt', hh_prim, hu'h, hh_min⟩
  rcases checkDepth0To1_sound sixTorus_depth0To1_ok hh_mem with
    ⟨nd, hnd_mem, hh1_eq, hBh, hsh, hBW, hWB⟩
  rcases sixTorusD1List_mem_idx hnd_mem with ⟨idx, hidx_lt, hget_nd⟩
  have hver1 : NodeD1Verified sixTorusD2MinTree nd := hget_nd ▸ hD1 idx hidx_lt
  rw [← hh1_eq] at hBh hsh hWB hh_prim hu'h hh_min
  let A1 : Matrix (Fin 2) (Fin 5) ℤ := u' * nd.W1.toMat
  let R1 : Matrix (Fin 5) (Fin 2) ℤ := nd.B.toMat * R'
  have hu' : u' = A1 * nd.B.toMat := (project_left_mul_eq hu'h hWB).symm
  have hAR1 : A1 * R1 = 1 := right_inv_project hR'_inv hu'h hWB
  have hg6 : ValidGram 6 (1 : Matrix (Fin 6) (Fin 6) ℤ) (1 : Matrix (Fin 6) (Fin 6) ℤ)
      (1 : Matrix (Fin 6) (Fin 6) ℤ) 1 :=
    ⟨by rw [Matrix.transpose_one, Matrix.mul_one], by omega, Matrix.det_one,
     by rw [Matrix.mul_one, one_smul], by rw [Matrix.mul_one, one_smul], Matrix.transpose_one⟩
  have hq1_pos : 0 < nd.h1.toFin ⬝ᵥ nd.h1.toFin := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ ∑ i : Fin 6, nd.h1.toFin i * nd.h1.toFin i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hzero_sum : ∑ i : Fin 6, nd.h1.toFin i * nd.h1.toFin i = 0 := le_antisymm hle hnn
    have hall0 : ∀ i : Fin 6, nd.h1.toFin i = 0 := by
      intro i
      have hi0 : nd.h1.toFin i * nd.h1.toFin i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (nd.h1.toFin j))).mp
          hzero_sum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi0
    exact hh_prim.1 (funext hall0)
  have hgi1 : checkGramInv5 (gram5 nd.B) nd.adj nd.dG = true := by
    rcases hver1 with ⟨_, _, _, _, hm1, _⟩
    unfold checkD1NodeMeta at hm1
    simp only [Bool.and_eq_true] at hm1
    exact hm1.1.1.1
  rcases checkGramInv5_spec hgi1 with ⟨_, hdetG1, _, hadjG1, _⟩
  have hdG1_eq : (nd.dG : ℤ) = nd.h1.toFin ⬝ᵥ nd.h1.toFin := by
    have hdet1 := det_unimodular_split_gram hBh hsh hBW hWB
      (one_ne_zero : (1 : ℤ) ≠ 0) Matrix.det_one
      (by rw [Matrix.mul_one, one_smul] : (1 : Matrix (Fin 6) (Fin 6) ℤ) * 1 = (1 : ℤ) • 1)
    rw [Matrix.mul_one, ← gram5_toMat, hdetG1, Matrix.one_mulVec] at hdet1
    exact hdet1
  have hmin1 : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A1 *ᵥ c' = 0 →
      3 * (nd.h1.toFin ⬝ᵥ nd.h1.toFin) * (nd.h1.toFin ⬝ᵥ nd.h1.toFin) ≤
        4 * (c' ⬝ᵥ (nd.adj.toMat *ᵥ c')) := by
    intro c' hc'_nz hA1c'
    have hG1_def : (gram5 nd.B).toMat =
        nd.B.toMat * (1 : Matrix (Fin 6) (Fin 6) ℤ) * nd.B.toMatᵀ := by
      rw [Matrix.mul_one, gram5_toMat]
    have hadjG1' : nd.adj.toMat * (gram5 nd.B).toMat =
        (nd.h1.toFin ⬝ᵥ nd.h1.toFin) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
      rw [hadjG1, hdG1_eq]
    have hkz := hg6.kz_three_quarters_bound hq1_pos hu'h
      (by rw [Matrix.one_mulVec])
      (fun c hc hu'c ↦ by rw [Matrix.one_mulVec]; exact hh_min c hc hu'c)
      hBh hBW hWB hG1_def hadjG1' hc'_nz hA1c'
    linarith
  have hu'_g2 := sixTorus_d1_node_sound hD2 hD3 hver1 hu' hAR1 hind' hno_pt'
    hBh hsh hBW hWB hmin1
  exact isSignedCoordPerm_trans hperm_u hu'_g2

end TruthMines.LonelyRunnerCodimensionFour
