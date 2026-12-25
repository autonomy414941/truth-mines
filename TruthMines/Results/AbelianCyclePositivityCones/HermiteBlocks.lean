module

public import TruthMines.Results.AbelianCyclePositivityCones.Transport

/-!
# Faithfulness of `iterPairContraction` on `(k, k)` Bi-Wedge Spans and `hermiteSymBlock` Calculus

This module develops two foundational tools shared by `HigherCodimStrongNotSym` and
`Question4_7Dichotomy`:
1. Basis-reduced faithfulness of `iterPairContraction` on `biWedgeSpan Λ k` (which contains both
   `StrongPositiveCone Λ k` and `CanonicalCycleSpace L R e k`).
2. Exact `hermiteSymBlock` calculus on `N^k_can(A × A)` (`k ≤ g`), including rank-`1` divisor
   product evaluation, canonical monomial anti-diagonal evaluation, triangular injectivity, and
   the `θ₀` cup-product down-right shift rule.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 1. Faithfulness of `iterPairContraction` on `(k, k)` bi-wedge spans -/

section BiWedgeFaithfulness

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_add_antiInterior {n : ℕ} (z : W) (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    holoInterior z a + antiInterior z a = a.curryLeft z := by
  ext v
  simp only [holoInterior, antiInterior, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
theorem curryLeft_comm_neg {n : ℕ} (x y : W) (b : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    (b.curryLeft x).curryLeft y = -((b.curryLeft y).curryLeft x) := by
  ext v
  change b (Matrix.vecCons x (Matrix.vecCons y v)) =
    -b (Matrix.vecCons y (Matrix.vecCons x v))
  let w : Fin (n + 2) → W := Matrix.vecCons y (Matrix.vecCons x v)
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by
    have := congrArg Fin.val h; norm_num at this
  have hswap :
      Matrix.vecCons x (Matrix.vecCons y v) = w ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ r =>
            have h0 : (r.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
            have h1 : (r.succ.succ : Fin (n + 2)) ≠ 1 :=
              fun h => Fin.succ_ne_zero r (Fin.succ_injective _ h)
            change v r = w (Equiv.swap (0 : Fin (n + 2)) 1 r.succ.succ)
            rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
            rfl
  rw [hswap]
  exact b.map_swap w h01

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem curryLeft_add_cov {n : ℕ} (z : W) (a b : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    (a + b).curryLeft z = a.curryLeft z + b.curryLeft z := by
  ext v; rfl

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem curryLeft_sub_cov {n : ℕ} (z : W) (a b : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    (a - b).curryLeft z = a.curryLeft z - b.curryLeft z := by
  ext v; rfl

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem curryLeft_csmul_cov {n : ℕ} (z : W) (c : ℂ) (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    (c • a).curryLeft z = c • a.curryLeft z := by
  ext v; rfl

omit [IsScalarTower ℝ ℂ W] in
theorem holoInterior_antiInterior_comm {n : ℕ} (x y : W) (b : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    holoInterior y (antiInterior x b) = -antiInterior x (holoInterior y b) := by
  unfold holoInterior antiInterior
  simp only [curryLeft_csmul_cov, curryLeft_add_cov, curryLeft_sub_cov]
  rw [curryLeft_comm_neg x y b, curryLeft_comm_neg x (Complex.I • y) b,
    curryLeft_comm_neg (Complex.I • x) y b, curryLeft_comm_neg (Complex.I • x) (Complex.I • y) b]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring

/-- Bidegree-`(p, q)` interior vanishing condition on `(q + p)`-covectors. -/
def HasBidegreeVanishing : (p q : ℕ) → (W [⋀^Fin (q + p)]→L[ℝ] ℂ) → Prop
  | 0, 0, _ => True
  | 0, q + 1, a =>
      (∀ y : W, holoInterior y a = 0) ∧
        ∀ x : W, HasBidegreeVanishing 0 q (antiInterior x a)
  | p + 1, 0, a =>
      (∀ x : W, antiInterior x a = 0) ∧
        ∀ y : W, HasBidegreeVanishing p 0 (holoInterior y a)
  | p + 1, q + 1, a =>
      (∀ y : W, HasBidegreeVanishing p (q + 1) (holoInterior y a)) ∧
      (∀ x : W, HasBidegreeVanishing (p + 1) q
        (antiInterior x
          (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ)
            (by omega : q + 1 + (p + 1) = (q + (p + 1)) + 1)) a)))

/-- Purely antiholomorphic sequential contraction `x 0, ..., x (q - 1)`. -/
def iterAntiOnly : (q : ℕ) → (Fin q → W) → (W [⋀^Fin q]→L[ℝ] ℂ) → ℂ
  | 0, _, a => a Fin.elim0
  | q + 1, x, a => iterAntiOnly q (x ∘ Fin.succ) (antiInterior (x 0) a)

/-- Sequential contraction applying `p` holomorphic contractions `y 0, ..., y (p - 1)` followed by
`q` antiholomorphic contractions `x 0, ..., x (q - 1)`. -/
def iterHoloAnti :
    (p : ℕ) → (q : ℕ) → (Fin p → W) → (Fin q → W) → (W [⋀^Fin (q + p)]→L[ℝ] ℂ) → ℂ
  | 0, q, _, x, a => iterAntiOnly q x a
  | p + 1, q, y, x, a => iterHoloAnti p q (y ∘ Fin.succ) x (holoInterior (y 0) a)

omit [IsScalarTower ℝ ℂ W] in
private theorem iterAntiOnly_neg :
    ∀ (q : ℕ) (x : Fin q → W) (b : W [⋀^Fin q]→L[ℝ] ℂ),
      iterAntiOnly q x (-b) = -iterAntiOnly q x b
  | 0, _, b => by change (-b) Fin.elim0 = -(b Fin.elim0); rfl
  | q + 1, x, b => by
      have ha : antiInterior (x 0) (-b) = -antiInterior (x 0) b := by
        ext v
        simp only [antiInterior, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
        change (1 / 2 : ℂ) * ((-b) (Matrix.vecCons (x 0) v) +
            Complex.I * (-b) (Matrix.vecCons (Complex.I • x 0) v)) =
          -((1 / 2 : ℂ) * (b (Matrix.vecCons (x 0) v) +
            Complex.I * b (Matrix.vecCons (Complex.I • x 0) v)))
        simp only [ContinuousAlternatingMap.neg_apply]
        ring
      change iterAntiOnly q (x ∘ Fin.succ) (antiInterior (x 0) (-b)) = _
      rw [ha]
      exact iterAntiOnly_neg q (x ∘ Fin.succ) _

omit [IsScalarTower ℝ ℂ W] in
private theorem iterHoloAnti_neg :
    ∀ (p q : ℕ) (y : Fin p → W) (x : Fin q → W) (b : W [⋀^Fin (q + p)]→L[ℝ] ℂ),
      iterHoloAnti p q y x (-b) = -iterHoloAnti p q y x b
  | 0, q, _, x, b => iterAntiOnly_neg q x b
  | p + 1, q, y, x, b => by
      have hh : holoInterior (y 0) (-b) = -holoInterior (y 0) b := by
        ext v
        simp only [holoInterior, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
        change (1 / 2 : ℂ) * ((-b) (Matrix.vecCons (y 0) v) -
            Complex.I * (-b) (Matrix.vecCons (Complex.I • y 0) v)) =
          -((1 / 2 : ℂ) * (b (Matrix.vecCons (y 0) v) -
            Complex.I * b (Matrix.vecCons (Complex.I • y 0) v)))
        simp only [ContinuousAlternatingMap.neg_apply]
        ring
      change iterHoloAnti p q (y ∘ Fin.succ) x (holoInterior (y 0) (-b)) = _
      rw [hh]
      exact iterHoloAnti_neg p q (y ∘ Fin.succ) x _

omit [IsScalarTower ℝ ℂ W] in
theorem iterHoloAnti_antiInterior_comm :
    ∀ (p q : ℕ) (y : Fin p → W) (x : Fin q → W) (z : W)
      (a : W [⋀^Fin (q + p + 1)]→L[ℝ] ℂ),
      iterHoloAnti p q y x (antiInterior z a) =
        ((-1 : ℂ) ^ p) *
          iterHoloAnti p (q + 1) y (Fin.cons z x)
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + p + 1 = q + 1 + p)) a)
  | 0, q, y, x, z, a => by
      have h0 :
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 0 + 1 = q + 1 + 0)) a = a :=
        covector_cast_self rfl a
      rw [h0, pow_zero, one_mul]
      rfl
  | p + 1, q, y, x, z, a => by
      change iterHoloAnti p q (y ∘ Fin.succ) x (holoInterior (y 0) (antiInterior z a)) = _
      rw [holoInterior_antiInterior_comm, iterHoloAnti_neg,
        iterHoloAnti_antiInterior_comm p q (y ∘ Fin.succ) x z (holoInterior (y 0) a)]
      have hEq1 : q + p + 1 = q + 1 + p := by omega
      have hEq2 : q + (p + 1) + 1 = q + 1 + (p + 1) := by omega
      have hcast_holo :
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holoInterior (y 0) a) =
            holoInterior (y 0) (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq2) a) := by
        symm
        exact holoInterior_cast hEq1 (y 0) a
      rw [hcast_holo, pow_succ]
      change -(((-1 : ℂ) ^ p) *
        iterHoloAnti (p + 1) (q + 1) y (Fin.cons z x)
          (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq2) a)) = _
      ring

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem covector_eq_zero_of_curryLeft {n : ℕ} (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ)
    (h : ∀ z : W, a.curryLeft z = 0) : a = 0 := by
  ext v
  have hv : v = Matrix.vecCons (v 0) (v ∘ Fin.succ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv]
  change (a.curryLeft (v 0)) (v ∘ Fin.succ) = 0
  rw [h (v 0)]
  rfl

omit [IsScalarTower ℝ ℂ W] in
private theorem eq_zero_of_iterHoloAnti_aux :
    ∀ (s p q : ℕ), p + q = s →
      ∀ (a : W [⋀^Fin (q + p)]→L[ℝ] ℂ),
        HasBidegreeVanishing p q a →
        (∀ (y : Fin p → W) (x : Fin q → W), iterHoloAnti p q y x a = 0) →
        a = 0
  | 0, 0, 0, _, a, _, h0 => by
      ext v
      have hv : v = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [hv]
      change iterHoloAnti 0 0 Fin.elim0 Fin.elim0 a = 0
      exact h0 Fin.elim0 Fin.elim0
  | 0, _ + 1, _, h, _, _, _ => by omega
  | 0, 0, _ + 1, h, _, _, _ => by omega
  | s + 1, 0, 0, h, _, _, _ => by omega
  | s + 1, 0, q + 1, hs, a, hb, h0 => by
      unfold HasBidegreeVanishing at hb
      obtain ⟨hholo, hanti⟩ := hb
      refine covector_eq_zero_of_curryLeft a fun z => ?_
      rw [← holoInterior_add_antiInterior z, hholo z, zero_add]
      exact eq_zero_of_iterHoloAnti_aux s 0 q (by omega) (antiInterior z a) (hanti z) fun y x =>
        h0 y (Fin.cons z x)
  | s + 1, p + 1, 0, hs, a, hb, h0 => by
      unfold HasBidegreeVanishing at hb
      obtain ⟨hanti, hholo⟩ := hb
      refine covector_eq_zero_of_curryLeft a fun z => ?_
      rw [← holoInterior_add_antiInterior z, hanti z, add_zero]
      exact eq_zero_of_iterHoloAnti_aux s p 0 (by omega) (holoInterior z a) (hholo z) fun y x =>
        h0 (Fin.cons z y) x
  | s + 1, p + 1, q + 1, hs, a, hb, h0 => by
      unfold HasBidegreeVanishing at hb
      obtain ⟨hholo, hanti⟩ := hb
      refine covector_eq_zero_of_curryLeft a fun z => ?_
      rw [← holoInterior_add_antiInterior z]
      have hh0 : holoInterior z a = 0 :=
        eq_zero_of_iterHoloAnti_aux s p (q + 1) (by omega) (holoInterior z a) (hholo z) fun y x =>
          h0 (Fin.cons z y) x
      have ha0 : antiInterior z a = 0 := by
        have hEqA : q + 1 + (p + 1) = (q + (p + 1)) + 1 := by omega
        have hEqSub : q + (p + 1) = q + 1 + p := by omega
        have hcast_eq :
            antiInterior z a =
              cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEqSub)
                (antiInterior z (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEqA) a)) := by
          rw [← antiInterior_cast hEqSub z, covector_cast_cast hEqA (congrArg (· + 1) hEqSub),
            covector_cast_self rfl]
        rw [hcast_eq]
        suffices ha' : antiInterior z (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEqA) a) = 0 by
          rw [ha', covector_cast_zero hEqSub]
        refine eq_zero_of_iterHoloAnti_aux s (p + 1) q (by omega) _ (hanti z) fun y x => ?_
        rw [iterHoloAnti_antiInterior_comm (p + 1) q y x z]
        have hcc :
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + (p + 1) + 1 = q + 1 + (p + 1)))
              (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEqA) a) = a := by
          rw [covector_cast_cast hEqA (by omega : q + (p + 1) + 1 = q + 1 + (p + 1))]
          exact covector_cast_self rfl a
        rw [hcc, h0 y (Fin.cons z x), mul_zero]
      rw [hh0, ha0, add_zero]

omit [IsScalarTower ℝ ℂ W] in
theorem eq_zero_of_iterHoloAnti_eq_zero (p q : ℕ) (a : W [⋀^Fin (q + p)]→L[ℝ] ℂ)
    (hb : HasBidegreeVanishing p q a)
    (h0 : ∀ (y : Fin p → W) (x : Fin q → W), iterHoloAnti p q y x a = 0) :
    a = 0 :=
  eq_zero_of_iterHoloAnti_aux (p + q) p q rfl a hb h0

omit [IsScalarTower ℝ ℂ W] in
theorem hasBidegreeVanishing_zero :
    ∀ (p q : ℕ), HasBidegreeVanishing p q (0 : W [⋀^Fin (q + p)]→L[ℝ] ℂ)
  | 0, 0 => by unfold HasBidegreeVanishing; trivial
  | 0, q + 1 => by
      unfold HasBidegreeVanishing
      refine ⟨fun y => holoInterior_zero y, fun x => ?_⟩
      rw [antiInterior_zero]; exact hasBidegreeVanishing_zero 0 q
  | p + 1, 0 => by
      unfold HasBidegreeVanishing
      refine ⟨fun x => antiInterior_zero x, fun y => ?_⟩
      rw [holoInterior_zero]; exact hasBidegreeVanishing_zero p 0
  | p + 1, q + 1 => by
      unfold HasBidegreeVanishing
      refine ⟨fun y => ?_, fun x => ?_⟩
      · rw [holoInterior_zero]; exact hasBidegreeVanishing_zero p (q + 1)
      · rw [covector_cast_zero (by omega : q + 1 + (p + 1) = (q + (p + 1)) + 1), antiInterior_zero]
        exact hasBidegreeVanishing_zero (p + 1) q

omit [IsScalarTower ℝ ℂ W] in
theorem hasBidegreeVanishing_add :
    ∀ (p q : ℕ) {a b : W [⋀^Fin (q + p)]→L[ℝ] ℂ},
      HasBidegreeVanishing p q a → HasBidegreeVanishing p q b →
      HasBidegreeVanishing p q (a + b)
  | 0, 0, _, _, _, _ => by unfold HasBidegreeVanishing; trivial
  | 0, q + 1, _, _, ha, hb => by
      unfold HasBidegreeVanishing at ha hb ⊢
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      refine ⟨fun y => by rw [holoInterior_add, ha1 y, hb1 y, add_zero], fun x => ?_⟩
      rw [antiInterior_add]; exact hasBidegreeVanishing_add 0 q (ha2 x) (hb2 x)
  | p + 1, 0, _, _, ha, hb => by
      unfold HasBidegreeVanishing at ha hb ⊢
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      refine ⟨fun x => by rw [antiInterior_add, ha1 x, hb1 x, add_zero], fun y => ?_⟩
      rw [holoInterior_add]; exact hasBidegreeVanishing_add p 0 (ha2 y) (hb2 y)
  | p + 1, q + 1, _, _, ha, hb => by
      unfold HasBidegreeVanishing at ha hb ⊢
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      refine ⟨fun y => ?_, fun x => ?_⟩
      · rw [holoInterior_add]; exact hasBidegreeVanishing_add p (q + 1) (ha1 y) (hb1 y)
      · rw [covector_cast_add (by omega : q + 1 + (p + 1) = (q + (p + 1)) + 1), antiInterior_add]
        exact hasBidegreeVanishing_add (p + 1) q (ha2 x) (hb2 x)

omit [IsScalarTower ℝ ℂ W] in
theorem hasBidegreeVanishing_csmul :
    ∀ (p q : ℕ) (c : ℂ) {a : W [⋀^Fin (q + p)]→L[ℝ] ℂ},
      HasBidegreeVanishing p q a → HasBidegreeVanishing p q (c • a)
  | 0, 0, _, _, _ => by unfold HasBidegreeVanishing; trivial
  | 0, q + 1, c, _, ha => by
      unfold HasBidegreeVanishing at ha ⊢
      obtain ⟨ha1, ha2⟩ := ha
      refine ⟨fun y => by rw [holoInterior_csmul, ha1 y]; ext v; simp, fun x => ?_⟩
      rw [antiInterior_csmul]; exact hasBidegreeVanishing_csmul 0 q c (ha2 x)
  | p + 1, 0, c, _, ha => by
      unfold HasBidegreeVanishing at ha ⊢
      obtain ⟨ha1, ha2⟩ := ha
      refine ⟨fun x => by rw [antiInterior_csmul, ha1 x]; ext v; simp, fun y => ?_⟩
      rw [holoInterior_csmul]; exact hasBidegreeVanishing_csmul p 0 c (ha2 y)
  | p + 1, q + 1, c, _, ha => by
      unfold HasBidegreeVanishing at ha ⊢
      obtain ⟨ha1, ha2⟩ := ha
      refine ⟨fun y => ?_, fun x => ?_⟩
      · rw [holoInterior_csmul]; exact hasBidegreeVanishing_csmul p (q + 1) c (ha1 y)
      · rw [covector_cast_csmul (by omega : q + 1 + (p + 1) = (q + (p + 1)) + 1), antiInterior_csmul]
        exact hasBidegreeVanishing_csmul (p + 1) q c (ha2 x)

omit [IsScalarTower ℝ ℂ W] in
theorem hasBidegreeVanishing_sum {ι : Type*} (p q : ℕ) (s : Finset ι)
    (f : ι → W [⋀^Fin (q + p)]→L[ℝ] ℂ)
    (hf : ∀ i ∈ s, HasBidegreeVanishing p q (f i)) :
    HasBidegreeVanishing p q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasBidegreeVanishing_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hasBidegreeVanishing_add p q (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem holoR_I_local (φ : W →L[ℂ] ℂ) (z : W) :
    holoR φ (Complex.I • z) = Complex.I * holoR φ z := by
  change φ (Complex.I • z) = Complex.I * φ z
  rw [φ.map_smul, smul_eq_mul]

private theorem antiR_I_local (ψ : W →L[ℂ] ℂ) (z : W) :
    antiR ψ (Complex.I • z) = -Complex.I * antiR ψ z := by
  change starRingEnd ℂ (ψ (Complex.I • z)) = -Complex.I * starRingEnd ℂ (ψ z)
  rw [ψ.map_smul, smul_eq_mul, map_mul, Complex.conj_I]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_zero_local {n : ℕ} (ξ : W →L[ℝ] ℂ) :
    leftWedge ξ (0 : W [⋀^Fin n]→L[ℝ] ℂ) = 0 := by
  rw [← leftWedgeCLM_apply, map_zero]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_csmul_local {n : ℕ} (ξ : W →L[ℝ] ℂ) (c : ℂ) (a : W [⋀^Fin n]→L[ℝ] ℂ) :
    leftWedge ξ (c • a) = c • leftWedge ξ a := by
  rw [← leftWedgeCLM_apply, map_smul, leftWedgeCLM_apply]

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_sum_local {ι : Type*} {n : ℕ} (ξ : W →L[ℝ] ℂ) (s : Finset ι)
    (f : ι → W [⋀^Fin n]→L[ℝ] ℂ) :
    leftWedge ξ (∑ i ∈ s, f i) = ∑ i ∈ s, leftWedge ξ (f i) := by
  rw [← leftWedgeCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => leftWedgeCLM_apply ξ (f i)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem leftWedge_cast_local {m₁ m₂ : ℕ} (h : m₁ = m₂) (ξ : W →L[ℝ] ℂ)
    (a : W [⋀^Fin m₁]→L[ℝ] ℂ) :
    leftWedge ξ (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) h) a) =
      cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (· + 1) h)) (leftWedge ξ a) := by
  subst h; rfl

private theorem holoInterior_antiWedge_local :
    ∀ (q : ℕ) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (y : W),
      holoInterior y (antiWedge (q + 1) ψ) = 0
  | 0, ψ, y => holoInterior_leftWedge_anti_zero (antiR (ψ 0)) (antiR_I_local (ψ 0)) _ y
  | q + 1, ψ, y => by
      change holoInterior y (leftWedge (antiR (ψ 0)) (antiWedge (q + 1) (ψ ∘ Fin.succ))) = 0
      rw [holoInterior_leftWedge_anti (antiR (ψ 0)) (antiR_I_local (ψ 0)),
        holoInterior_antiWedge_local q (ψ ∘ Fin.succ) y, leftWedge_zero_local, neg_zero]

private theorem holoInterior_holOnAnti_local :
    ∀ (p q : ℕ) (φ : Fin (p + 1) → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)) (y : W),
      holoInterior y (holOnAnti (p + 1) q φ ψ) =
        ∑ r : Fin (p + 1), ((-1 : ℂ) ^ r.1 * φ r y) • holOnAnti p q (φ ∘ r.succAbove) ψ
  | 0, 0, φ, ψ, y => by
      rw [Fin.sum_univ_one]
      simpa [holOnAnti, holoR] using
        holoInterior_leftWedge_holo_zero (holoR (φ 0)) (holoR_I_local (φ 0)) (antiWedge 0 ψ) y
  | 0, q + 1, φ, ψ, y => by
      rw [Fin.sum_univ_one]
      change holoInterior y (leftWedge (holoR (φ 0)) (antiWedge (q + 1) ψ)) = _
      have hk := holoInterior_leftWedge_holo (holoR (φ 0)) (holoR_I_local (φ 0))
        (antiWedge (q + 1) ψ) y
      rw [holoInterior_antiWedge_local q ψ y, leftWedge_zero_local, add_zero] at hk
      simpa [holOnAnti, holoR] using hk
  | p + 1, q, φ, ψ, y => by
      change holoInterior y (leftWedge (holoR (φ 0)) (holOnAnti (p + 1) q (φ ∘ Fin.succ) ψ)) = _
      have hk := holoInterior_leftWedge_holo (holoR (φ 0)) (holoR_I_local (φ 0))
        (holOnAnti (p + 1) q (φ ∘ Fin.succ) ψ) y
      rw [eq_sub_of_add_eq hk, holoInterior_holOnAnti_local p q (φ ∘ Fin.succ) ψ y,
        leftWedge_sum_local]
      rw [Fin.sum_univ_succ (f := fun r : Fin (p + 2) =>
        ((-1 : ℂ) ^ r.1 * φ r y) • holOnAnti (p + 1) q (φ ∘ r.succAbove) ψ)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [holoR, Fin.succAbove_zero]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [leftWedge_csmul_local]
        have hcomp : (φ ∘ r.succ.succAbove) ∘ Fin.succ = (φ ∘ Fin.succ) ∘ r.succAbove := by
          funext j; simp [Fin.succ_succAbove_succ]
        have h0 : (φ ∘ r.succ.succAbove) 0 = φ 0 := by simp
        change -(((-1 : ℂ) ^ r.1 * (φ ∘ Fin.succ) r y) •
            leftWedge (holoR (φ 0)) (holOnAnti p q ((φ ∘ Fin.succ) ∘ r.succAbove) ψ)) =
          ((-1 : ℂ) ^ r.succ.1 * φ r.succ y) •
            leftWedge (holoR ((φ ∘ r.succ.succAbove) 0))
              (holOnAnti p q ((φ ∘ r.succ.succAbove) ∘ Fin.succ) ψ)
        rw [h0, hcomp, Fin.val_succ, pow_succ]
        simp only [Function.comp_apply, mul_neg, mul_one, neg_mul]
        exact (neg_smul _ _).symm

private theorem antiInterior_antiWedge_local :
    ∀ (q : ℕ) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (x : W),
      antiInterior x (antiWedge (q + 1) ψ) =
        ∑ s : Fin (q + 1), ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
          antiWedge q (ψ ∘ s.succAbove)
  | 0, ψ, x => by
      rw [Fin.sum_univ_one]
      simpa [antiWedge, antiR] using
        antiInterior_leftWedge_anti_zero (antiR (ψ 0)) (antiR_I_local (ψ 0)) (unitCov0 W) x
  | q + 1, ψ, x => by
      change antiInterior x (leftWedge (antiR (ψ 0)) (antiWedge (q + 1) (ψ ∘ Fin.succ))) = _
      have hk := antiInterior_leftWedge_anti (antiR (ψ 0)) (antiR_I_local (ψ 0))
        (antiWedge (q + 1) (ψ ∘ Fin.succ)) x
      rw [eq_sub_of_add_eq hk, antiInterior_antiWedge_local q (ψ ∘ Fin.succ) x,
        leftWedge_sum_local]
      rw [Fin.sum_univ_succ (f := fun s : Fin (q + 2) =>
        ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) • antiWedge (q + 1) (ψ ∘ s.succAbove))]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [antiR, Fin.succAbove_zero]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [leftWedge_csmul_local]
        have hcomp : (ψ ∘ s.succ.succAbove) ∘ Fin.succ = (ψ ∘ Fin.succ) ∘ s.succAbove := by
          funext j; simp [Fin.succ_succAbove_succ]
        have h0 : (ψ ∘ s.succ.succAbove) 0 = ψ 0 := by simp
        change -(((-1 : ℂ) ^ s.1 * starRingEnd ℂ ((ψ ∘ Fin.succ) s x)) •
            leftWedge (antiR (ψ 0)) (antiWedge q ((ψ ∘ Fin.succ) ∘ s.succAbove))) =
          ((-1 : ℂ) ^ s.succ.1 * starRingEnd ℂ (ψ s.succ x)) •
            leftWedge (antiR ((ψ ∘ s.succ.succAbove) 0))
              (antiWedge q ((ψ ∘ s.succ.succAbove) ∘ Fin.succ))
        rw [h0, hcomp, Fin.val_succ, pow_succ]
        simp only [Function.comp_apply, mul_neg, mul_one, neg_mul]
        exact (neg_smul _ _).symm

omit [IsScalarTower ℝ ℂ W] in
private theorem antiInterior_leftWedge_holo_zero_local
    (ξ : W →L[ℝ] ℂ) (hξ : ∀ z : W, ξ (Complex.I • z) = Complex.I * ξ z)
    (a : W [⋀^Fin 0]→L[ℝ] ℂ) (x : W) :
    antiInterior x (leftWedge ξ a) = 0 := by
  ext u
  have hu : u = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [hu]
  change (1 / 2 : ℂ) *
      ((leftWedge ξ a) (Matrix.vecCons x Fin.elim0) +
        Complex.I * (leftWedge ξ a) (Matrix.vecCons (Complex.I • x) Fin.elim0)) = 0
  rw [leftWedge_apply, leftWedge_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  have hr1 : Fin.removeNth 0 (Matrix.vecCons x Fin.elim0) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  have hr2 : Fin.removeNth 0 (Matrix.vecCons (Complex.I • x) Fin.elim0) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hr1, hr2, hξ]
  ring_nf; rw [Complex.I_sq]; ring

private theorem antiInterior_holOnAnti_zero_local :
    ∀ (p : ℕ) (φ : Fin (p + 1) → (W →L[ℂ] ℂ)) (ψ : Fin 0 → (W →L[ℂ] ℂ)) (x : W),
      antiInterior x (holOnAnti (p + 1) 0 φ ψ) = 0
  | 0, φ, ψ, x =>
      antiInterior_leftWedge_holo_zero_local (holoR (φ 0)) (holoR_I_local (φ 0)) (antiWedge 0 ψ) x
  | p + 1, φ, ψ, x => by
      change antiInterior x (leftWedge (holoR (φ 0)) (holOnAnti (p + 1) 0 (φ ∘ Fin.succ) ψ)) = 0
      rw [antiInterior_leftWedge_holo (holoR (φ 0)) (holoR_I_local (φ 0)),
        antiInterior_holOnAnti_zero_local p (φ ∘ Fin.succ) ψ x, leftWedge_zero_local, neg_zero]

private theorem antiInterior_holOnAnti_local :
    ∀ (p q : ℕ) (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin (q + 1) → (W →L[ℂ] ℂ)) (x : W),
      antiInterior x
        (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 1 + p = q + p + 1))
          (holOnAnti p (q + 1) φ ψ)) =
        (-1 : ℂ) ^ p •
          ∑ s : Fin (q + 1), ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
            holOnAnti p q φ (ψ ∘ s.succAbove)
  | 0, q, _, ψ, x => by
      rw [covector_cast_self rfl]
      simpa [holOnAnti] using antiInterior_antiWedge_local q ψ x
  | p + 1, q, φ, ψ, x => by
      have hcast :
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ)
            (by omega : q + 1 + (p + 1) = q + (p + 1) + 1))
            (holOnAnti (p + 1) (q + 1) φ ψ) =
          leftWedge (holoR (φ 0))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 1 + p = q + p + 1))
              (holOnAnti p (q + 1) (φ ∘ Fin.succ) ψ)) := by
        change cast _ (leftWedge (holoR (φ 0)) (holOnAnti p (q + 1) (φ ∘ Fin.succ) ψ)) = _
        rw [leftWedge_cast_local (by omega : q + 1 + p = q + p + 1)]
      rw [hcast, antiInterior_leftWedge_holo (holoR (φ 0)) (holoR_I_local (φ 0)),
        antiInterior_holOnAnti_local p q (φ ∘ Fin.succ) ψ x, leftWedge_csmul_local,
        leftWedge_sum_local]
      have hsum_eq :
          (∑ s : Fin (q + 1),
            leftWedge (holoR (φ 0))
              (((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) •
                holOnAnti p q (φ ∘ Fin.succ) (ψ ∘ s.succAbove))) =
          ∑ s : Fin (q + 1),
            ((-1 : ℂ) ^ s.1 * starRingEnd ℂ (ψ s x)) • holOnAnti (p + 1) q φ (ψ ∘ s.succAbove) :=
        Finset.sum_congr rfl fun s _ => leftWedge_csmul_local _ _ _
      rw [hsum_eq, pow_succ, mul_neg, mul_one]
      ext u
      simp [ContinuousAlternatingMap.smul_apply]

private theorem hasBidegreeVanishing_holOnAnti_aux :
    ∀ (s p q : ℕ), p + q = s →
      ∀ (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)),
        HasBidegreeVanishing p q (holOnAnti p q φ ψ)
  | 0, 0, 0, _, _, _ => by unfold HasBidegreeVanishing; trivial
  | 0, _ + 1, _, h, _, _ => by omega
  | 0, 0, _ + 1, h, _, _ => by omega
  | s + 1, 0, 0, h, _, _ => by omega
  | s + 1, 0, q + 1, hs, φ, ψ => by
      unfold HasBidegreeVanishing
      refine ⟨fun y => holoInterior_antiWedge_local q ψ y, fun x => ?_⟩
      change HasBidegreeVanishing 0 q (antiInterior x (antiWedge (q + 1) ψ))
      rw [antiInterior_antiWedge_local]
      exact hasBidegreeVanishing_sum 0 q Finset.univ _ fun r _ =>
        hasBidegreeVanishing_csmul 0 q _
          (hasBidegreeVanishing_holOnAnti_aux s 0 q (by omega) φ (ψ ∘ r.succAbove))
  | s + 1, p + 1, 0, hs, φ, ψ => by
      unfold HasBidegreeVanishing
      refine ⟨fun x => antiInterior_holOnAnti_zero_local p φ ψ x, fun y => ?_⟩
      rw [holoInterior_holOnAnti_local]
      exact hasBidegreeVanishing_sum p 0 Finset.univ _ fun r _ =>
        hasBidegreeVanishing_csmul p 0 _
          (hasBidegreeVanishing_holOnAnti_aux s p 0 (by omega) (φ ∘ r.succAbove) ψ)
  | s + 1, p + 1, q + 1, hs, φ, ψ => by
      unfold HasBidegreeVanishing
      refine ⟨fun y => ?_, fun x => ?_⟩
      · rw [holoInterior_holOnAnti_local]
        exact hasBidegreeVanishing_sum p (q + 1) Finset.univ _ fun r _ =>
          hasBidegreeVanishing_csmul p (q + 1) _
            (hasBidegreeVanishing_holOnAnti_aux s p (q + 1) (by omega) (φ ∘ r.succAbove) ψ)
      · rw [antiInterior_holOnAnti_local]
        exact hasBidegreeVanishing_csmul (p + 1) q _
          (hasBidegreeVanishing_sum (p + 1) q Finset.univ _ fun r _ =>
            hasBidegreeVanishing_csmul (p + 1) q _
              (hasBidegreeVanishing_holOnAnti_aux s (p + 1) q (by omega) φ (ψ ∘ r.succAbove)))

theorem hasBidegreeVanishing_holOnAnti (p q : ℕ)
    (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)) :
    HasBidegreeVanishing p q (holOnAnti p q φ ψ) :=
  hasBidegreeVanishing_holOnAnti_aux (p + q) p q rfl φ ψ

theorem iterPairContraction_eq_csmul_iterHoloAnti :
    ∀ (k : ℕ) (x y : Fin k → W) (a : W [⋀^Fin (k + k)]→L[ℝ] ℂ),
      iterPairContraction k x y
        (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : k + k = 2 * k)) a) =
        ((-2 * Complex.I : ℂ) ^ k * (-1 : ℂ) ^ (k * (k - 1) / 2)) *
          iterHoloAnti k k y x a
  | 0, _, _, a => by simp [iterPairContraction, iterHoloAnti, iterAntiOnly]
  | k + 1, x, y, a => by
      have hEq0 : 2 * (k + 1) = 2 * k + 2 := by omega
      have hEq1 : (k + 1) + (k + 1) = 2 * (k + 1) := by omega
      have hEq2 : (k + 1) + (k + 1) = (2 * k + 1) + 1 := by omega
      have hEq3 : k + k = 2 * k := by omega
      have hEq4 : (k + 1) + k = 2 * k + 1 := by omega
      have hEq5 : (k + 1) + k = k + k + 1 := by omega
      change iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
        (pairContraction (x 0) (y 0)
          (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq0)
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) a))) = _
      rw [covector_cast_cast hEq1 hEq0]
      unfold pairContraction
      rw [iterPairContraction_csmul]
      have hholo :
          holoInterior (y 0) (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq2) a) =
            cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq4) (holoInterior (y 0) a) :=
        holoInterior_cast hEq4 (y 0) a
      have hpc :
          antiInterior (x 0)
            (holoInterior (y 0) (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq2) a)) =
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq3)
            (antiInterior (x 0)
              (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq5) (holoInterior (y 0) a))) := by
        rw [hholo, ← antiInterior_cast hEq3 (x 0),
          covector_cast_cast hEq5 (congrArg (· + 1) hEq3)]
      change ((-2 * Complex.I : ℂ) *
        iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
          (antiInterior (x 0)
            (holoInterior (y 0) (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq2) a)))) = _
      rw [hpc, iterPairContraction_eq_csmul_iterHoloAnti k (x ∘ Fin.succ) (y ∘ Fin.succ),
        iterHoloAnti_antiInterior_comm k k (y ∘ Fin.succ) (x ∘ Fin.succ) (x 0)]
      have hcc :
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : k + k + 1 = k + 1 + k))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq5) (holoInterior (y 0) a)) =
          holoInterior (y 0) a := by
        rw [covector_cast_cast hEq5 (by omega : k + k + 1 = k + 1 + k)]
        exact covector_cast_self rfl _
      have hcons : Fin.cons (x 0) (x ∘ Fin.succ) = x := Fin.cons_self_tail x
      rw [hcc, hcons]
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ m =>
            have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [Nat.add_sub_cancel, htri, pow_add, pow_succ]
      have hdef :
          iterHoloAnti k (k + 1) (y ∘ Fin.succ) x (holoInterior (y 0) a) =
            iterHoloAnti (k + 1) (k + 1) y x a := rfl
      rw [hdef]
      ring

theorem eq_zero_of_iterPairContraction_eq_zero (k : ℕ) (ω : W [⋀^Fin (2 * k)]→L[ℝ] ℂ)
    (hb : HasBidegreeVanishing k k
      (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 2 * k = k + k)) ω))
    (h0 : ∀ x y : Fin k → W, iterPairContraction k x y ω = 0) :
    ω = 0 := by
  have hEq1 : 2 * k = k + k := by omega
  have hEq2 : k + k = 2 * k := by omega
  let a := cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) ω
  have ha_back : cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq2) a = ω := by
    dsimp [a]; rw [covector_cast_cast hEq1 hEq2]; exact covector_cast_self rfl ω
  suffices ha0 : a = 0 by
    rw [← ha_back, ha0, covector_cast_zero hEq2]
  refine eq_zero_of_iterHoloAnti_eq_zero k k a hb fun y x => ?_
  have hc := iterPairContraction_eq_csmul_iterHoloAnti k x y a
  rw [ha_back, h0 x y] at hc
  have hne : ((-2 * Complex.I : ℂ) ^ k * (-1 : ℂ) ^ (k * (k - 1) / 2)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero k ?_) (pow_ne_zero _ (by norm_num))
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (mul_eq_zero.mp hc.symm).resolve_left hne

end BiWedgeFaithfulness

section BiWedgeCohomologySpan

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- Complex linear span in `H^{2k}_{dR}(ComplexTorus Λ)` of pure `(k, k)` bi-wedge classes
`torusDeRhamEquiv Λ (2 * k) (biWedge k φ ψ)`. -/
def biWedgeSpan (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    Submodule ℂ (TorusDeRhamCohomology Λ (2 * k)) :=
  Submodule.span ℂ {α | ∃ φ ψ : Fin k → (W →L[ℂ] ℂ),
    α = torusDeRhamEquiv Λ (2 * k) (biWedge k φ ψ)}

theorem biWedgeSpan_hasBidegreeVanishing
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ biWedgeSpan Λ k) :
    HasBidegreeVanishing k k
      (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 2 * k = k + k))
        ((torusDeRhamEquiv Λ (2 * k)).symm α)) := by
  have hEq1 : 2 * k = k + k := by omega
  have hEq2 : k + k = 2 * k := by omega
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨φ, ψ, rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    unfold biWedge
    rw [covector_cast_csmul hEq1, covector_cast_cast hEq2 hEq1, covector_cast_self rfl]
    exact hasBidegreeVanishing_csmul k k _ (hasBidegreeVanishing_holOnAnti k k φ ψ)
  · rw [map_zero, covector_cast_zero hEq1]
    exact hasBidegreeVanishing_zero k k
  · intro x y _ _ hx hy
    rw [map_add, covector_cast_add hEq1]
    exact hasBidegreeVanishing_add k k hx hy
  · intro c x _ hx
    rw [LinearEquiv.map_smul, covector_cast_csmul hEq1]
    exact hasBidegreeVanishing_csmul k k c hx

/-- **Coordinate-Free Contraction Faithfulness on `biWedgeSpan`**:
Two classes in `biWedgeSpan Λ k` coincide if and only if their `iterPairContraction k` forms agree
on all `k`-tuples `x, y : Fin k → W`. -/
theorem cohom_eq_of_iterPairContraction_eq
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {α β : TorusDeRhamCohomology Λ (2 * k)}
    (hα : α ∈ biWedgeSpan Λ k) (hβ : β ∈ biWedgeSpan Λ k)
    (heq : ∀ x y : Fin k → W,
      iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm α) =
        iterPairContraction k x y ((torusDeRhamEquiv Λ (2 * k)).symm β)) :
    α = β := by
  rw [← sub_eq_zero]
  apply (torusDeRhamEquiv Λ (2 * k)).symm.injective
  rw [map_zero]
  refine eq_zero_of_iterPairContraction_eq_zero k _
    (biWedgeSpan_hasBidegreeVanishing Λ k ((biWedgeSpan Λ k).sub_mem hα hβ)) fun x y => ?_
  have hsub :
      (torusDeRhamEquiv Λ (2 * k)).symm (α - β) =
        (torusDeRhamEquiv Λ (2 * k)).symm α - (torusDeRhamEquiv Λ (2 * k)).symm β := map_sub _ _ _
  have hneg :
      (torusDeRhamEquiv Λ (2 * k)).symm α - (torusDeRhamEquiv Λ (2 * k)).symm β =
        (torusDeRhamEquiv Λ (2 * k)).symm α +
          (-1 : ℂ) • (torusDeRhamEquiv Λ (2 * k)).symm β := by
    ext v; simp [sub_eq_add_neg]
  rw [hsub, hneg, iterPairContraction_add, iterPairContraction_csmul, heq x y]
  simp

theorem decomposableStrongClass_mem_biWedgeSpan
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) :
    decomposableStrongClass Λ k ℓ ∈ biWedgeSpan Λ k := by
  refine Submodule.subset_span ⟨ℓ, ℓ, ?_⟩
  rw [← decomposableStrongClass_covector Λ k ℓ, LinearEquiv.apply_symm_apply]

theorem strongPositiveCone_subset_biWedgeSpan
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    StrongPositiveCone Λ k ⊆ (biWedgeSpan Λ k : Set (TorusDeRhamCohomology Λ (2 * k))) := by
  rintro α ⟨m, c, ℓ, _, rfl⟩
  exact (biWedgeSpan Λ k).sum_mem fun r _ =>
    (biWedgeSpan Λ k).smul_mem (c r : ℂ) (decomposableStrongClass_mem_biWedgeSpan Λ k (ℓ r))

omit [FiniteDimensional ℝ W] in
private theorem leftWedge_antiR_holOnAnti_local :
    ∀ (p q : ℕ) (η : W →L[ℂ] ℂ) (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ)),
      leftWedge (antiR η) (holOnAnti p q φ ψ) =
        (-1 : ℂ) ^ p •
          cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : q + 1 + p = q + p + 1))
            (holOnAnti p (q + 1) φ (Fin.cons η ψ))
  | 0, q, η, _, ψ => by
      rw [covector_cast_self rfl]
      simp [holOnAnti, antiWedge]
  | p + 1, q, η, φ, ψ => by
      change leftWedge (antiR η) (leftWedge (holoR (φ 0)) (holOnAnti p q (φ ∘ Fin.succ) ψ)) = _
      rw [leftWedge_comm, leftWedge_antiR_holOnAnti_local p q η (φ ∘ Fin.succ) ψ,
        leftWedge_csmul_local, leftWedge_cast_local (by omega : q + 1 + p = q + p + 1),
        pow_succ, mul_neg, mul_one]
      ext u
      simp [holOnAnti, ContinuousAlternatingMap.smul_apply]

theorem elem11_cup_biWedge
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (η : W →L[ℂ] ℂ) (φ ψ : Fin k → (W →L[ℂ] ℂ)) :
    cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct Λ 2 (2 * k)
        (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector η))
        (torusDeRhamEquiv Λ (2 * k) (biWedge k φ ψ))) =
      torusDeRhamEquiv Λ (2 * (k + 1)) (biWedge (k + 1) (Fin.cons η φ) (Fin.cons η ψ)) := by
  apply (torusDeRhamEquiv Λ (2 * (k + 1))).symm.injective
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  rw [cohom_symm_cast Λ h2k, torusCupProduct, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [elementaryPositive11Covector, biWedge]
  rw [wedgeCovector_csmul_left, wedgeCovector_csmul_right, covector_cast_csmul h2k,
    covector_cast_csmul h2k]
  have hEq1 : k + k = 2 * k := by omega
  have hwedge :
      cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
        (wedgeCovector
          (leftWedge (holoR η) (leftWedge (antiR η) (unitCov0 W)))
          (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ))) =
      (-1 : ℂ) ^ k •
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ)
          (by omega : (k + 1) + (k + 1) = 2 * (k + 1)))
          (holOnAnti (k + 1) (k + 1) (Fin.cons η φ) (Fin.cons η ψ)) := by
    have hstep1 := wedgeCovector_leftWedge_pair (holoR η) (antiR η)
      (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ))
    have hstep2 :
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
          (wedgeCovector
            (leftWedge (holoR η) (leftWedge (antiR η) (unitCov0 W)))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ))) =
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 2 * k + 2 = 2 * (k + 1)))
          (leftWedge (holoR η) (leftWedge (antiR η)
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ)))) := by
      rw [← hstep1, covector_cast_cast (Nat.add_comm 2 (2 * k))
        (by omega : 2 * k + 2 = 2 * (k + 1))]
    rw [hstep2, leftWedge_cast_local hEq1,
      leftWedge_cast_local (congrArg (· + 1) hEq1),
      covector_cast_cast (congrArg (· + 1) (congrArg (· + 1) hEq1))
        (by omega : 2 * k + 2 = 2 * (k + 1))]
    rw [leftWedge_antiR_holOnAnti_local k k η φ ψ, leftWedge_csmul_local,
      leftWedge_cast_local (by omega : k + 1 + k = k + k + 1),
      covector_cast_csmul (by omega : k + k + 1 + 1 = 2 * (k + 1)),
      covector_cast_cast (congrArg (· + 1) (by omega : k + 1 + k = k + k + 1))
        (by omega : k + k + 1 + 1 = 2 * (k + 1))]
    rfl
  change (Complex.I / 2 : ℂ) •
      (((-1 : ℂ) ^ (k * (k - 1) / 2) * (Complex.I / 2 : ℂ) ^ k) •
        cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) h2k)
          (wedgeCovector
            (leftWedge (holoR η) (leftWedge (antiR η) (unitCov0 W)))
            (cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) hEq1) (holOnAnti k k φ ψ)))) = _
  rw [hwedge, smul_smul, smul_smul]
  congr 1
  have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  rw [Nat.add_sub_cancel, htri, pow_add, pow_succ]
  ring

theorem elem11Span_cup_biWedgeSpan
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {δ : TorusDeRhamCohomology Λ 2} {β : TorusDeRhamCohomology Λ (2 * k)}
    (hδ : δ ∈ elem11Span Λ) (hβ : β ∈ biWedgeSpan Λ k) :
    cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct Λ 2 (2 * k) δ β) ∈ biWedgeSpan Λ (k + 1) := by
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hδ
  · rintro _ ⟨η, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hβ
    · rintro _ ⟨φ, ψ, rfl⟩
      rw [elem11_cup_biWedge]
      exact Submodule.subset_span ⟨Fin.cons η φ, Fin.cons η ψ, rfl⟩
    · rw [torusCupProduct_zero_right]
      have hz :
          cast (congrArg (TorusDeRhamCohomology Λ) h2k) (0 : TorusDeRhamCohomology Λ (2 + 2 * k)) =
          0 := by
        have := cohom_cast_csmul Λ h2k 0 (0 : TorusDeRhamCohomology Λ (2 + 2 * k))
        simpa using this
      rw [hz]; exact (biWedgeSpan Λ (k + 1)).zero_mem
    · intro b₁ b₂ _ _ hb₁ hb₂
      rw [torusCupProduct_add_right, cohom_cast_add Λ h2k]
      exact (biWedgeSpan Λ (k + 1)).add_mem hb₁ hb₂
    · intro c b _ hb
      rw [torusCupProduct_csmul_right, cohom_cast_csmul Λ h2k]
      exact (biWedgeSpan Λ (k + 1)).smul_mem c hb
  · rw [torusCupProduct_zero_left]
    have hz :
        cast (congrArg (TorusDeRhamCohomology Λ) h2k) (0 : TorusDeRhamCohomology Λ (2 + 2 * k)) =
        0 := by
      have := cohom_cast_csmul Λ h2k 0 (0 : TorusDeRhamCohomology Λ (2 + 2 * k))
      simpa using this
    rw [hz]; exact (biWedgeSpan Λ (k + 1)).zero_mem
  · intro d₁ d₂ _ _ hd₁ hd₂
    rw [torusCupProduct_add_left, cohom_cast_add Λ h2k]
    exact (biWedgeSpan Λ (k + 1)).add_mem hd₁ hd₂
  · intro c d _ hd
    rw [torusCupProduct_csmul_left, cohom_cast_csmul Λ h2k]
    exact (biWedgeSpan Λ (k + 1)).smul_mem c hd

theorem torusIterCupProduct_mem_biWedgeSpan
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2),
      (∀ j, δ j ∈ elem11Span Λ) → torusIterCupProduct Λ k δ ∈ biWedgeSpan Λ k
  | 0, _, _ => by
      have h0 : torusIterCupProduct Λ 0 (fun j : Fin 0 => Fin.elim0 j) =
          decomposableStrongClass Λ 0 Fin.elim0 := rfl
      exact decomposableStrongClass_mem_biWedgeSpan Λ 0 Fin.elim0
  | k + 1, δ, hδ =>
      elem11Span_cup_biWedgeSpan Λ k (hδ 0)
        (torusIterCupProduct_mem_biWedgeSpan Λ k (δ ∘ Fin.succ) fun j => hδ j.succ)

/-- **Permutation Invariance of `torusIterCupProduct` on `(1, 1)` Classes**:
Reordering the degree-`2` factors `δ : Fin k → elem11Span Λ` by any permutation `π ∈ S_k` leaves
`torusIterCupProduct Λ k δ` unchanged. -/
theorem torusIterCupProduct_perm_of_elem11Span
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2)
    (hδ : ∀ j, δ j ∈ elem11Span Λ) (π : Equiv.Perm (Fin k)) :
    torusIterCupProduct Λ k (δ ∘ π) = torusIterCupProduct Λ k δ := by
  refine cohom_eq_of_iterPairContraction_eq Λ k
    (torusIterCupProduct_mem_biWedgeSpan Λ k (δ ∘ π) fun j => hδ (π j))
    (torusIterCupProduct_mem_biWedgeSpan Λ k δ hδ) fun x y => ?_
  rw [iterPairContraction_iterCup_of_elem11Span Λ k (δ ∘ π) (fun j => hδ (π j)) x y,
    iterPairContraction_iterCup_of_elem11Span Λ k δ hδ x y]
  let ePerm : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) := Equiv.mulRight π
  rw [← Equiv.sum_comp ePerm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp ePerm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod :
      (∏ i : Fin k, h11Form Λ ((δ ∘ π) i) (x (ePerm σ i)) (y (ePerm τ i))) =
        ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i)) := by
    rw [← Equiv.prod_comp π.symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [ePerm]
    simp
  rw [hprod]
  have hsign :
      (Equiv.Perm.sign (ePerm σ) : ℤ) * (Equiv.Perm.sign (ePerm τ) : ℤ) =
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) := by
    dsimp [ePerm]
    rw [map_mul, map_mul]
    push_cast
    have hsq : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    calc
      (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign π : ℤ) *
          ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign π : ℤ))
        = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
            ((Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ)) := by ring
      _ = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) := by rw [hsq, mul_one]
  simp only [zsmul_eq_mul]
  have hsignC :
      ((Equiv.Perm.sign (ePerm σ) : ℤ) : ℂ) * ((Equiv.Perm.sign (ePerm τ) : ℤ) : ℂ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
    exact_mod_cast hsign
  calc
    ((Equiv.Perm.sign (ePerm σ) : ℤ) : ℂ) *
        (((Equiv.Perm.sign (ePerm τ) : ℤ) : ℂ) * ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i)))
      = (((Equiv.Perm.sign (ePerm σ) : ℤ) : ℂ) * ((Equiv.Perm.sign (ePerm τ) : ℤ) : ℂ)) *
          ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i)) := by ring
    _ = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i)) := by rw [hsignC]
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin k, h11Form Λ (δ i) (x (σ i)) (y (τ i))) := by
          ring

end BiWedgeCohomologySpan

section PowerTorusBasisFaithfulness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

theorem canonicalCycleSpace_subset_biWedgeSpan
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) (e k : ℕ) :
    CanonicalCycleSpace L R e k ⊆
      (biWedgeSpan (powerLattice L e) k : Set (TorusDeRhamCohomology (powerLattice L e) (2 * k))) := by
  rintro α ⟨m, c, δ, hδ, rfl⟩
  exact (biWedgeSpan (powerLattice L e) k).sum_mem fun r _ =>
    (biWedgeSpan (powerLattice L e) k).smul_mem (c r : ℂ)
      (torusIterCupProduct_mem_biWedgeSpan (powerLattice L e) k (δ r) fun j =>
        canonicalDivisor_mem_elem11Span L R hB (hδ r j))

/-- Basis vector `Pi.single a.1 (u a.2)` of `Fin e → V` indexed by `(p, s) : Fin e × Fin g`. -/
def powerBasisVec {g e : ℕ} (u : Module.Basis (Fin g) ℂ V) (a : Fin e × Fin g) : Fin e → V :=
  Pi.single a.1 (u a.2)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem eq_sum_powerBasisVec {g e : ℕ} (u : Module.Basis (Fin g) ℂ V) (z : Fin e → V) :
    z = ∑ a : Fin e × Fin g, u.coord a.2 (z a.1) • powerBasisVec u a := by
  ext p
  simp only [Finset.sum_apply, Pi.smul_apply, powerBasisVec]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same]
    exact (u.sum_repr (z p)).symm
  · intro q _ hqp
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Pi.single_eq_of_ne (Ne.symm hqp), smul_zero]
  · simp

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem det_linear_expand_powerBasis {g e k : ℕ}
    (u : Module.Basis (Fin g) ℂ V) (φ : Fin k → ((Fin e → V) →L[ℂ] ℂ))
    (y : Fin k → (Fin e → V)) :
    Matrix.det (fun i j : Fin k => φ i (y j)) =
      ∑ B : Fin k → Fin e × Fin g,
        (∏ j : Fin k, u.coord (B j).2 (y j (B j).1)) *
          Matrix.det (fun i j : Fin k => φ i (powerBasisVec u (B j))) := by
  have hcol (i j : Fin k) :
      φ i (y j) =
        ∑ a : Fin e × Fin g, u.coord a.2 (y j a.1) * φ i (powerBasisVec u a) := by
    conv_lhs => rw [eq_sum_powerBasisVec u (y j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [φ i |>.map_smul, smul_eq_mul]
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j : Fin k => φ i (y j)
  let MB (B : Fin k → Fin e × Fin g) : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j : Fin k => φ i (powerBasisVec u (B j))
  change M.det = ∑ B : Fin k → Fin e × Fin g,
    (∏ j : Fin k, u.coord (B j).2 (y j (B j).1)) * (MB B).det
  rw [Matrix.det_apply']
  conv_rhs =>
    arg 2; ext B
    rw [Matrix.det_apply']
  have hterm (σ : Equiv.Perm (Fin k)) :
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin k, M (σ j) j) =
        ∑ B : Fin k → Fin e × Fin g,
          (∏ j : Fin k, u.coord (B j).2 (y j (B j).1)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin k, MB B (σ j) j) := by
    have hprodL :
        (∏ j : Fin k, M (σ j) j) =
          ∏ j : Fin k, ∑ a : Fin e × Fin g,
            u.coord a.2 (y j a.1) * φ (σ j) (powerBasisVec u a) :=
      Finset.prod_congr rfl fun j _ => hcol (σ j) j
    rw [hprodL, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hprodR :
        (∏ j : Fin k, MB B (σ j) j) =
          ∏ j : Fin k, φ (σ j) (powerBasisVec u (B j)) :=
      Finset.prod_congr rfl fun j _ => rfl
    rw [hprodR, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => (Finset.mul_sum _ _ _).symm

/-- **Basis-Tuple Faithfulness of `iterPairContraction` on `biWedgeSpan (powerLattice L e) k`**:
Two classes in `biWedgeSpan (powerLattice L e) k` coincide as soon as their `iterPairContraction k`
values agree on all `k`-tuples of basis vectors `powerBasisVec u (A j)`. -/
theorem cohom_eq_of_iterPairContraction_basis_eq
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g e k : ℕ} (u : Module.Basis (Fin g) ℂ V)
    {α β : TorusDeRhamCohomology (powerLattice L e) (2 * k)}
    (hα : α ∈ biWedgeSpan (powerLattice L e) k) (hβ : β ∈ biWedgeSpan (powerLattice L e) k)
    (hbasis : ∀ A B : Fin k → Fin e × Fin g,
      iterPairContraction k (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L e) (2 * k)).symm α) =
      iterPairContraction k (fun j => powerBasisVec u (A j)) (fun j => powerBasisVec u (B j))
        ((torusDeRhamEquiv (powerLattice L e) (2 * k)).symm β)) :
    α = β := by
  have hexpand_span :
      ∀ γ ∈ biWedgeSpan (powerLattice L e) k, ∀ x y : Fin k → (Fin e → V),
        iterPairContraction k x y ((torusDeRhamEquiv (powerLattice L e) (2 * k)).symm γ) =
          ∑ A : Fin k → Fin e × Fin g, ∑ B : Fin k → Fin e × Fin g,
            (∏ j : Fin k, starRingEnd ℂ (u.coord (A j).2 (x j (A j).1))) *
              (∏ j : Fin k, u.coord (B j).2 (y j (B j).1)) *
              iterPairContraction k (fun j => powerBasisVec u (A j))
                (fun j => powerBasisVec u (B j))
                ((torusDeRhamEquiv (powerLattice L e) (2 * k)).symm γ) := by
    intro γ hγ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hγ
    · rintro _ ⟨φ, ψ, rfl⟩ x y
      rw [LinearEquiv.symm_apply_apply, iterPairContraction_biWedge,
        det_linear_expand_powerBasis u ψ x, det_linear_expand_powerBasis u φ y,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [iterPairContraction_biWedge, map_mul, map_prod]
      ring
    · intro x y
      simp [map_zero, iterPairContraction_zero]
    · intro γ₁ γ₂ _ _ h₁ h₂ x y
      rw [map_add, iterPairContraction_add, h₁ x y, h₂ x y, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [iterPairContraction_add]
      ring
    · intro c γ₀ _ h₀ x y
      simp only [LinearEquiv.map_smul, iterPairContraction_csmul]
      rw [h₀ x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => by ring
  refine cohom_eq_of_iterPairContraction_eq (powerLattice L e) k hα hβ fun x y => ?_
  rw [hexpand_span α hα x y, hexpand_span β hβ x y]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [hbasis A B]

end PowerTorusBasisFaithfulness

/-! ### 2. `hermiteSymBlock` calculus on `N^k_can(A × A)` (`k ≤ g`) -/

section HermiteSymBlockCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

theorem hermiteSymBlock_zero
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V) :
    hermiteSymBlock L hkg u (0 : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) = 0 := by
  ext i j
  simp [hermiteSymBlock, map_zero, iterPairContraction_zero]

theorem hermiteSymBlock_add
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α β : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
    hermiteSymBlock L hkg u (α + β) =
      hermiteSymBlock L hkg u α + hermiteSymBlock L hkg u β := by
  ext i j
  rw [Matrix.add_apply]
  unfold hermiteSymBlock
  simp only [map_add, iterPairContraction_add, Finset.sum_add_distrib, Complex.add_re]

theorem hermiteSymBlock_real_smul
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (c : ℝ) (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
    hermiteSymBlock L hkg u ((c : ℂ) • α) = c • hermiteSymBlock L hkg u α := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold hermiteSymBlock
  simp only [LinearEquiv.map_smul, iterPairContraction_csmul, ← Finset.mul_sum]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem hermiteSymBlock_sub
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α β : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
    hermiteSymBlock L hkg u (α - β) =
      hermiteSymBlock L hkg u α - hermiteSymBlock L hkg u β := by
  have hneg : α - β = α + ((-1 : ℝ) : ℂ) • β := by simp [sub_eq_add_neg]
  rw [hneg, hermiteSymBlock_add, hermiteSymBlock_real_smul]
  ext i j; simp [sub_eq_add_neg]

theorem hermiteSymBlock_sum {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
    hermiteSymBlock L hkg u (∑ r ∈ s, f r) = ∑ r ∈ s, hermiteSymBlock L hkg u (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermiteSymBlock_zero]
  | @insert r s hr ih => rw [Finset.sum_insert hr, hermiteSymBlock_add, ih, Finset.sum_insert hr]

theorem hermiteSymBlock_psd_of_semiPositive
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hkg : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)}
    (hα : α ∈ SemiPositiveCone (powerLattice L 2) k)
    (z : Fin (k + 1) → ℝ) :
    0 ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), z i * hermiteSymBlock L hkg u α i j * z j := by
  let cardIdx (S : Finset (Fin k)) : Fin (k + 1) :=
    ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
  let eqv : Finset (Fin k) ≃ Fin (Fintype.card (Finset (Fin k))) :=
    Fintype.equivFin (Finset (Fin k))
  let c : Fin (Fintype.card (Finset (Fin k))) → ℂ :=
    fun r => (z (cardIdx (eqv.symm r)) : ℂ)
  let x : Fin (Fintype.card (Finset (Fin k))) → Fin k → (Fin 2 → V) :=
    fun r => symTupleForSubset hkg u (eqv.symm r)
  have hpos := hα.2 (Fintype.card (Finset (Fin k))) c x
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm α
  have hrew :
      (∑ r₁ : Fin (Fintype.card (Finset (Fin k))),
       ∑ r₂ : Fin (Fintype.card (Finset (Fin k))),
        starRingEnd ℂ (c r₁) * c r₂ * iterPairContraction k (x r₁) (x r₂) ω) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (z i : ℂ) * (z j : ℂ) *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
           ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
             iterPairContraction k (symTupleForSubset hkg u S) (symTupleForSubset hkg u T) ω) := by
    dsimp only [c, x]
    rw [Equiv.sum_comp eqv.symm (fun S =>
      ∑ r₂ : Fin (Fintype.card (Finset (Fin k))),
        starRingEnd ℂ (z (cardIdx S) : ℂ) * (z (cardIdx (eqv.symm r₂)) : ℂ) *
          iterPairContraction k (symTupleForSubset hkg u S)
            (symTupleForSubset hkg u (eqv.symm r₂)) ω)]
    conv_lhs =>
      arg 2; ext S
      rw [Equiv.sum_comp eqv.symm (fun T =>
        starRingEnd ℂ (z (cardIdx S) : ℂ) * (z (cardIdx T) : ℂ) *
          iterPairContraction k (symTupleForSubset hkg u S) (symTupleForSubset hkg u T) ω)]
    have hfib1 :
        ∀ f : Finset (Fin k) → ℂ,
          (∑ S : Finset (Fin k), f S) =
            ∑ i : Fin (k + 1),
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => cardIdx S = i), f S := fun f =>
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm
    have hfilt (i : Fin (k + 1)) :
        Finset.univ.filter (fun S : Finset (Fin k) => cardIdx S = i) =
          Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1) := by
      ext S
      simp [cardIdx, Fin.ext_iff]
    rw [hfib1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfilt i]
    trans ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
        ∑ j : Fin (k + 1),
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
            starRingEnd ℂ (z (cardIdx S) : ℂ) * (z (cardIdx T) : ℂ) *
              iterPairContraction k (symTupleForSubset hkg u S) (symTupleForSubset hkg u T) ω
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [hfib1]
      refine Finset.sum_congr rfl fun j _ => by rw [hfilt j]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hi : cardIdx S = i := Fin.ext (Finset.mem_filter.mp hS).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hj : cardIdx T = j := Fin.ext (Finset.mem_filter.mp hT).2
      rw [hi, hj, Complex.conj_ofReal]
  change 0 ≤ (∑ r₁, ∑ r₂, starRingEnd ℂ (c r₁) * c r₂ * iterPairContraction k (x r₁) (x r₂) ω).re at hpos
  rw [hrew, Complex.re_sum] at hpos
  refine le_trans hpos (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hreal :
      ((z i : ℂ) * (z j : ℂ) *
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
         ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
           iterPairContraction k (symTupleForSubset hkg u S) (symTupleForSubset hkg u T) ω)).re =
      z i * hermiteSymBlock L hkg u α i j * z j := by
    rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold hermiteSymBlock
    dsimp only [ω]
    ring
  exact hreal

/-- Homogeneous degree-`k` symmetric polynomial coefficient
`[x^i y^{k - i}] ∏_{m = 0}^{k - 1} (v m 0 * x + v m 1 * y)`. -/
def polySymCoeff (k : ℕ) (v : Fin k → Fin 2 → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
    ∏ m : Fin k, (if m ∈ S then v m 0 else v m 1)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem factorHerm_symTupleForSubset {g k : ℕ} (hkg : k ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S T : Finset (Fin k)) (r₁ r₂ : Fin k) (p q : Fin 2) :
    factorHerm u (symTupleForSubset hkg u S r₁ p) (symTupleForSubset hkg u T r₂ q) =
      if r₁ = r₂ ∧ p = (if r₁ ∈ S then 0 else 1) ∧ q = (if r₂ ∈ T then 0 else 1) then 1 else 0 := by
  let pS : Fin 2 := if r₁ ∈ S then 0 else 1
  let pT : Fin 2 := if r₂ ∈ T then 0 else 1
  have hS : symTupleForSubset hkg u S r₁ = Pi.single pS (u ⟨r₁.1, Nat.lt_of_lt_of_le r₁.2 hkg⟩) := by
    unfold symTupleForSubset
    by_cases h : r₁ ∈ S <;> simp [pS, h]
  have hT : symTupleForSubset hkg u T r₂ = Pi.single pT (u ⟨r₂.1, Nat.lt_of_lt_of_le r₂.2 hkg⟩) := by
    unfold symTupleForSubset
    by_cases h : r₂ ∈ T <;> simp [pT, h]
  rw [hS, hT]
  change factorHerm u ((Pi.single pS (u ⟨r₁.1, _⟩) : Fin 2 → V) p)
    ((Pi.single pT (u ⟨r₂.1, _⟩) : Fin 2 → V) q) =
    if r₁ = r₂ ∧ p = pS ∧ q = pT then 1 else 0
  by_cases hp : p = pS
  · subst hp
    by_cases hq : q = pT
    · subst hq
      simp only [Pi.single_eq_same, factorHerm_basis, and_self, and_true]
      have hiff : (⟨r₁.1, Nat.lt_of_lt_of_le r₁.2 hkg⟩ : Fin g) =
          ⟨r₂.1, Nat.lt_of_lt_of_le r₂.2 hkg⟩ ↔ r₁ = r₂ := by
        simp [Fin.ext_iff]
      by_cases hr : r₁ = r₂
      · rw [ite_eq_left (hiff.mpr hr), ite_eq_left hr]
      · rw [ite_eq_right (fun h => hr (hiff.mp h)), ite_eq_right hr]
    · simp [factorHerm_zero_right, hq]
  · simp [factorHerm_zero_left, hp]

/-- **Exact Rank-`1` Outer-Product Formula for `hermiteSymBlock` on Divisor Products**:
For any `k` vectors `v 0, ..., v (k - 1) ∈ ℝ²`,
`hermiteSymBlock (∏_{m=0}^{k-1} rankOneDivisor (v m)) = k! • (polySymCoeff k v) (polySymCoeff k v)^T`. -/
theorem hermiteSymBlock_iterCup_rankOneDivisor
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (v : Fin k → Fin 2 → ℝ) (i j : Fin (k + 1)) :
    hermiteSymBlock L hkg u
      (torusIterCupProduct (powerLattice L 2) k (fun m => rankOneDivisor L R 2 (v m))) i j =
      (Nat.factorial k : ℝ) * polySymCoeff k v i * polySymCoeff k v j := by
  have hspan (m : Fin k) : rankOneDivisor L R 2 (v m) ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (divisorOfSymMatrix_mem_canonicalDivisorSpace L R 2 _)
  have hSymm (m : Fin k) : Matrix.IsSymm (fun p q : Fin 2 => v m p * v m q) := by
    ext p q; change v m q * v m p = v m p * v m q; ring
  have hh11 (m : Fin k) (S T : Finset (Fin k)) (r₁ r₂ : Fin k) :
      h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v m))
        (symTupleForSubset hkg u S r₁) (symTupleForSubset hkg u T r₂) =
      if r₁ = r₂ then
        (((if r₁ ∈ S then v m 0 else v m 1) * (if r₂ ∈ T then v m 0 else v m 1) : ℝ) : ℂ)
      else 0 := by
    unfold rankOneDivisor
    rw [h11Form_divisorOfSymMatrix L R u hu 2 _ (hSymm m)]
    simp_rw [factorHerm_symTupleForSubset hkg u S T r₁ r₂]
    by_cases hr : r₁ = r₂
    · subst hr
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;> simp [hS, hT, Complex.ofReal_mul]
    · simp [hr]
  have hpair (S T : Finset (Fin k)) :
      iterPairContraction k (symTupleForSubset hkg u S) (symTupleForSubset hkg u T)
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm
          (torusIterCupProduct (powerLattice L 2) k (fun m => rankOneDivisor L R 2 (v m)))) =
      ((∑ σ : Equiv.Perm (Fin k),
        (∏ m : Fin k, (if σ m ∈ S then v m 0 else v m 1)) *
          (∏ m : Fin k, (if σ m ∈ T then v m 0 else v m 1)) : ℝ) : ℂ) := by
    rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) k _ hspan]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single σ]
    · have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp only [hh11, ↓reduceIte, smul_smul, hsq, one_zsmul]
      rw [← Complex.ofReal_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    · intro τ _ hτσ
      have hex : ∃ m : Fin k, σ m ≠ τ m := by
        by_contra hall; push Not at hall; exact hτσ (Equiv.ext hall).symm
      obtain ⟨m, hm⟩ := hex
      have hz :
          (∏ n : Fin k, h11Form (powerLattice L 2) (rankOneDivisor L R 2 (v n))
            (symTupleForSubset hkg u S (σ n)) (symTupleForSubset hkg u T (τ n))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hh11, ite_eq_right hm])
      rw [hz, smul_zero, smul_zero]
    · simp
  unfold hermiteSymBlock
  simp_rw [hpair, ← Complex.ofReal_sum, Complex.ofReal_re]
  -- Swap `∑ σ` outside `∑ S` and `∑ T`, and reindex `S' = S.map σ.symm.toEmbedding`.
  conv_lhs =>
    arg 2; ext S
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hper_sigma (σ : Equiv.Perm (Fin k)) :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
       ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
        (∏ m : Fin k, (if σ m ∈ S then v m 0 else v m 1)) *
          (∏ m : Fin k, (if σ m ∈ T then v m 0 else v m 1))) =
      polySymCoeff k v i * polySymCoeff k v j := by
    let mapPerm : Finset (Fin k) ≃ Finset (Fin k) :=
      { toFun := fun S => S.map σ.toEmbedding
        invFun := fun S => S.map σ.symm.toEmbedding
        left_inv := fun S => by ext x; simp
        right_inv := fun S => by ext x; simp }
    have hreindex (d : ℕ) (f : Finset (Fin k) → ℝ) :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = d), f S) =
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = d),
            f (mapPerm S') := by
      refine Finset.sum_bij (fun S _ => mapPerm.symm S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm,
          Equiv.coe_fn_symm_mk, Finset.card_map] at hS ⊢
        exact hS
      · intro S₁ _ S₂ _ h; exact mapPerm.symm.injective h
      · intro S' hS'
        refine ⟨mapPerm S', ?_, mapPerm.symm_apply_apply S'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm,
          Equiv.coe_fn_mk, Finset.card_map] at hS' ⊢
        exact hS'
      · intro S _; rw [mapPerm.apply_symm_apply]
    rw [hreindex i.1]
    have hinner (S' : Finset (Fin k)) :
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
          (∏ m : Fin k, (if σ m ∈ mapPerm S' then v m 0 else v m 1)) *
            (∏ m : Fin k, (if σ m ∈ T then v m 0 else v m 1))) =
        (∏ m : Fin k, (if m ∈ S' then v m 0 else v m 1)) * polySymCoeff k v j := by
      rw [hreindex j.1, ← Finset.mul_sum]
      congr 1
      · refine Finset.prod_congr rfl fun m _ => by simp [mapPerm]
      · unfold polySymCoeff
        refine Finset.sum_congr rfl fun T' _ =>
          Finset.prod_congr rfl fun m _ => by simp [mapPerm]
    simp_rw [hinner, ← Finset.sum_mul]
    rfl
  simp_rw [hper_sigma]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]

/-! ### Canonical monomial basis `θ₀^a ⌣ θ₁^b ⌣ λ_{0,1}^{k - (a + b)}`, `θ₀`-shift, and injectivity -/

/-- Canonical degree-`2` factor tuple of length `k` placing `θ₀` on `0 .. a - 1`, `θ₁` on
`a .. a + b - 1`, and `λ_{0,1}` on `a + b .. k - 1`. -/
def canMonTuple
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {k : ℕ} (a b : ℕ) : Fin k → TorusDeRhamCohomology (powerLattice L 2) 2 :=
  fun n =>
    if n.1 < a then factorThetaClass L R 2 0
    else if n.1 < a + b then factorThetaClass L R 2 1
    else poincareCrossClass L R 2 0 1

/-- Canonical codimension-`k` monomial `θ₀^a ⌣ θ₁^b ⌣ λ_{0,1}^{k - (a + b)}` on `A × A`. -/
def canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k a b : ℕ) : TorusDeRhamCohomology (powerLattice L 2) (2 * k) :=
  torusIterCupProduct (powerLattice L 2) k (canMonTuple L R a b)

theorem canMonTuple_mem_canonicalDivisorSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {k : ℕ} (a b : ℕ) (n : Fin k) :
    canMonTuple L R (k := k) a b n ∈ CanonicalDivisorSpace L R 2 := by
  unfold canMonTuple
  split_ifs
  · exact factorThetaClass_mem_canonicalDivisorSpace L R 2 0
  · exact factorThetaClass_mem_canonicalDivisorSpace L R 2 1
  · exact poincareCrossClass_mem_canonicalDivisorSpace L R 2 (by decide)

theorem canMonomial_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k a b : ℕ) :
    canMonomial L R k a b ∈ CanonicalCycleSpace L R 2 k :=
  torusIterCupProduct_mem_canonicalCycleSpace L R 2 k _
    (canMonTuple_mem_canonicalDivisorSpace L R a b)

/-- Index set of pairs `(a, b) ∈ Fin (k + 1) × Fin (k + 1)` with `a + b ≤ k`. -/
def canMonIndexSet (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1.1 + p.2.1 ≤ k

private theorem canonicalDivisor_two_decomp
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {δ : TorusDeRhamCohomology (powerLattice L 2) 2}
    (hδ : δ ∈ CanonicalDivisorSpace L R 2) :
    ∃ c₀ c₁ c₂ : ℝ,
      δ = (c₀ : ℂ) • factorThetaClass L R 2 0 +
          (c₁ : ℂ) • factorThetaClass L R 2 1 +
          (c₂ : ℂ) • poincareCrossClass L R 2 0 1 := by
  obtain ⟨a, b, hb0, rfl⟩ := hδ
  refine ⟨a 0, a 1, b 0 1 + b 1 0, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [hb0 0, hb0 1, poincareCrossClass_comm L R 2 1 0]
  simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_add, add_smul]
  abel

private theorem cup_canMonomial_theta0
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k a b : ℕ) :
    cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
        (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct (powerLattice L 2) 2 (2 * k)
        (factorThetaClass L R 2 0) (canMonomial L R k a b)) =
      canMonomial L R (k + 1) (a + 1) b := by
  unfold canMonomial
  let D : Fin (k + 1) → TorusDeRhamCohomology (powerLattice L 2) 2 :=
    canMonTuple L R (a + 1) b
  have h0 : D 0 = factorThetaClass L R 2 0 := by simp [D, canMonTuple]
  have hsucc : D ∘ Fin.succ = canMonTuple L R (k := k) a b := by
    funext j
    change canMonTuple L R (k := k + 1) (a + 1) b j.succ = canMonTuple L R (k := k) a b j
    unfold canMonTuple
    simp only [Fin.val_succ]
    have h1 : j.1 + 1 < a + 1 ↔ j.1 < a := by omega
    have h2 : j.1 + 1 < a + 1 + b ↔ j.1 < a + b := by omega
    by_cases ha : j.1 < a
    · rw [ite_eq_left (h1.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (fun h => ha (h1.mp h)), ite_eq_right ha]
      by_cases hab : j.1 < a + b
      · rw [ite_eq_left (h2.mpr hab), ite_eq_left hab]
      · rw [ite_eq_right (fun h => hab (h2.mp h)), ite_eq_right hab]
  change _ = cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (by omega))
    (torusCupProduct (powerLattice L 2) 2 (2 * k) (D 0)
      (torusIterCupProduct (powerLattice L 2) k (D ∘ Fin.succ)))
  rw [h0, hsucc]

private theorem cup_canMonomial_theta1
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    {k a b : ℕ} (hab : a + b ≤ k) :
    cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
        (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct (powerLattice L 2) 2 (2 * k)
        (factorThetaClass L R 2 1) (canMonomial L R k a b)) =
      canMonomial L R (k + 1) a (b + 1) := by
  let D : Fin (k + 1) → TorusDeRhamCohomology (powerLattice L 2) 2 :=
    Fin.cons (factorThetaClass L R 2 1) (canMonTuple L R (k := k) a b)
  have hLHS :
      cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
          (by omega : 2 + 2 * k = 2 * (k + 1)))
        (torusCupProduct (powerLattice L 2) 2 (2 * k)
          (factorThetaClass L R 2 1) (canMonomial L R k a b)) =
      torusIterCupProduct (powerLattice L 2) (k + 1) D := by
    have h0 : D 0 = factorThetaClass L R 2 1 := rfl
    have hsucc : D ∘ Fin.succ = canMonTuple L R (k := k) a b := by funext j; rfl
    change _ = cast _ (torusCupProduct _ 2 (2 * k) (D 0) (torusIterCupProduct _ k (D ∘ Fin.succ)))
    rw [h0, hsucc]; rfl
  rw [hLHS]
  unfold canMonomial
  let i_a : Fin (k + 1) := ⟨a, by omega⟩
  let π : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i_a
  have hperm : canMonTuple L R (k := k + 1) a (b + 1) ∘ π = D := by
    funext j
    cases j using Fin.cases with
    | zero =>
        change canMonTuple L R (k := k + 1) a (b + 1) (Equiv.swap 0 i_a 0) = factorThetaClass L R 2 1
        rw [Equiv.swap_apply_left]
        unfold canMonTuple
        have h1 : ¬(i_a.1 < a) := by simp [i_a]
        have h2 : i_a.1 < a + (b + 1) := by simp [i_a]
        rw [ite_eq_right h1, ite_eq_left h2]
    | succ r =>
        change canMonTuple L R (k := k + 1) a (b + 1) (Equiv.swap 0 i_a r.succ) =
          canMonTuple L R (k := k) a b r
        by_cases hra : r.succ = i_a
        · rw [hra, Equiv.swap_apply_right]
          have ha_pos : 0 < a := by
            have : r.1 + 1 = a := congrArg Fin.val hra
            omega
          have hr_lt : r.1 < a := by
            have : r.1 + 1 = a := congrArg Fin.val hra
            omega
          unfold canMonTuple
          simp [ha_pos, hr_lt]
        · have hne0 : r.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero r
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hra]
          unfold canMonTuple
          simp only [Fin.val_succ]
          by_cases hr1 : r.1 < a
          · have hs1 : r.1 + 1 < a := by
              have hne_val : r.1 + 1 ≠ a := fun h => hra (Fin.ext h)
              omega
            rw [ite_eq_left hs1, ite_eq_left hr1]
          · have hs1 : ¬(r.1 + 1 < a) := by omega
            have hiff2 : r.1 + 1 < a + (b + 1) ↔ r.1 < a + b := by omega
            rw [ite_eq_right hs1, ite_eq_right hr1]
            by_cases hr2 : r.1 < a + b
            · rw [ite_eq_left (hiff2.mpr hr2), ite_eq_left hr2]
            · rw [ite_eq_right (fun h => hr2 (hiff2.mp h)), ite_eq_right hr2]
  rw [← hperm]
  exact torusIterCupProduct_perm_of_elem11Span (powerLattice L 2) (k + 1) _
    (fun n => canonicalDivisor_mem_elem11Span L R hB
      (canMonTuple_mem_canonicalDivisorSpace L R a (b + 1) n)) π

private theorem cup_canMonomial_cross
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    {k a b : ℕ} (hab : a + b ≤ k) :
    cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
        (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusCupProduct (powerLattice L 2) 2 (2 * k)
        (poincareCrossClass L R 2 0 1) (canMonomial L R k a b)) =
      canMonomial L R (k + 1) a b := by
  let D : Fin (k + 1) → TorusDeRhamCohomology (powerLattice L 2) 2 :=
    Fin.cons (poincareCrossClass L R 2 0 1) (canMonTuple L R (k := k) a b)
  have hLHS :
      cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
          (by omega : 2 + 2 * k = 2 * (k + 1)))
        (torusCupProduct (powerLattice L 2) 2 (2 * k)
          (poincareCrossClass L R 2 0 1) (canMonomial L R k a b)) =
      torusIterCupProduct (powerLattice L 2) (k + 1) D := by
    have h0 : D 0 = poincareCrossClass L R 2 0 1 := rfl
    have hsucc : D ∘ Fin.succ = canMonTuple L R (k := k) a b := by funext j; rfl
    change _ = cast _ (torusCupProduct _ 2 (2 * k) (D 0) (torusIterCupProduct _ k (D ∘ Fin.succ)))
    rw [h0, hsucc]; rfl
  rw [hLHS]
  unfold canMonomial
  let i_a : Fin (k + 1) := ⟨a, by omega⟩
  let i_ab : Fin (k + 1) := ⟨a + b, by omega⟩
  let π : Equiv.Perm (Fin (k + 1)) := Equiv.swap i_a i_ab * Equiv.swap 0 i_a
  have hperm : canMonTuple L R (k := k + 1) a b ∘ π = D := by
    funext j
    cases j using Fin.cases with
    | zero =>
        change canMonTuple L R (k := k + 1) a b (Equiv.swap i_a i_ab (Equiv.swap 0 i_a 0)) =
          poincareCrossClass L R 2 0 1
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
        unfold canMonTuple
        have h1 : ¬(i_ab.1 < a) := by simp [i_ab]
        have h2 : ¬(i_ab.1 < a + b) := by simp [i_ab]
        rw [ite_eq_right h1, ite_eq_right h2]
    | succ r =>
        change canMonTuple L R (k := k + 1) a b (Equiv.swap i_a i_ab (Equiv.swap 0 i_a r.succ)) =
          canMonTuple L R (k := k) a b r
        have hne0 : r.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero r
        by_cases hra : r.succ = i_a
        · rw [hra, Equiv.swap_apply_right]
          have hval_a : r.1 + 1 = a := congrArg Fin.val hra
          have ha_pos : 0 < a := by omega
          have hr_lt : r.1 < a := by omega
          have h0_ne_ia : (0 : Fin (k + 1)) ≠ i_a := fun h => by
            have : 0 = a := congrArg Fin.val h; omega
          have h0_ne_iab : (0 : Fin (k + 1)) ≠ i_ab := fun h => by
            have : 0 = a + b := congrArg Fin.val h; omega
          rw [Equiv.swap_apply_of_ne_of_ne h0_ne_ia h0_ne_iab]
          unfold canMonTuple
          simp [ha_pos, hr_lt]
        · rw [Equiv.swap_apply_of_ne_of_ne hne0 hra]
          by_cases hrab : r.succ = i_ab
          · rw [hrab, Equiv.swap_apply_right]
            have hval_ab : r.1 + 1 = a + b := congrArg Fin.val hrab
            have hval_ne_a : r.1 + 1 ≠ a := fun h => hra (Fin.ext h)
            have hb_pos : 0 < b := by omega
            unfold canMonTuple
            have h1 : ¬(i_a.1 < a) := by simp [i_a]
            have h2 : i_a.1 < a + b := by simp [i_a, hb_pos]
            have h3 : ¬(r.1 < a) := by omega
            have h4 : r.1 < a + b := by omega
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]
          · rw [Equiv.swap_apply_of_ne_of_ne hra hrab]
            unfold canMonTuple
            simp only [Fin.val_succ]
            by_cases hr1 : r.1 < a
            · have hs1 : r.1 + 1 < a := by
                have : r.1 + 1 ≠ a := fun h => hra (Fin.ext h)
                omega
              rw [ite_eq_left hs1, ite_eq_left hr1]
            · have hs1 : ¬(r.1 + 1 < a) := by omega
              rw [ite_eq_right hs1, ite_eq_right hr1]
              by_cases hr2 : r.1 < a + b
              · have hs2 : r.1 + 1 < a + b := by
                  have : r.1 + 1 ≠ a + b := fun h => hrab (Fin.ext h)
                  omega
                rw [ite_eq_left hs2, ite_eq_left hr2]
              · have hs2 : ¬(r.1 + 1 < a + b) := by omega
                rw [ite_eq_right hs2, ite_eq_right hr2]
  rw [← hperm]
  exact torusIterCupProduct_perm_of_elem11Span (powerLattice L 2) (k + 1) _
    (fun n => canonicalDivisor_mem_elem11Span L R hB
      (canMonTuple_mem_canonicalDivisorSpace L R a b n)) π

/-- Every `α ∈ CanonicalCycleSpace L R 2 k` expands as a real linear combination of the canonical
monomials `canMonomial L R k p.1.1 p.2.1` over `p ∈ canMonIndexSet k`. -/
theorem canonicalCycle_eq_sum_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) :
    ∀ (k : ℕ) {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)},
      α ∈ CanonicalCycleSpace L R 2 k →
      ∃ μ : Fin (k + 1) × Fin (k + 1) → ℝ,
        α = ∑ p ∈ canMonIndexSet k, (μ p : ℂ) • canMonomial L R k p.1.1 p.2.1 := by
  have hsingle :
      ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology (powerLattice L 2) 2),
        (∀ j, δ j ∈ CanonicalDivisorSpace L R 2) →
        ∃ μ : Fin (k + 1) × Fin (k + 1) → ℝ,
          torusIterCupProduct (powerLattice L 2) k δ =
            ∑ p ∈ canMonIndexSet k, (μ p : ℂ) • canMonomial L R k p.1.1 p.2.1 := by
    intro k
    induction k with
    | zero =>
        intro δ _
        refine ⟨fun _ => 1, ?_⟩
        have hset : canMonIndexSet 0 = {(0, 0)} := by
          ext ⟨a, b⟩
          fin_cases a; fin_cases b; simp [canMonIndexSet]
        rw [hset, Finset.sum_singleton, Complex.ofReal_one, one_smul]
        rfl
    | succ k ih =>
        intro δ hδ
        obtain ⟨c₀, c₁, c₂, hd0⟩ := canonicalDivisor_two_decomp L R (hδ 0)
        obtain ⟨μ, hμ⟩ := ih (δ ∘ Fin.succ) (fun j => hδ j.succ)
        have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
        let F : Fin (k + 2) × Fin (k + 2) → ℝ := fun q =>
          (if h0 : 1 ≤ q.1.1 ∧ q.1.1 - 1 + q.2.1 ≤ k then
            c₀ * μ (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1, by omega⟩) else 0) +
          (if h1 : 1 ≤ q.2.1 ∧ q.1.1 + (q.2.1 - 1) ≤ k then
            c₁ * μ (⟨q.1.1, by omega⟩, ⟨q.2.1 - 1, by omega⟩) else 0) +
          (if h2 : q.1.1 + q.2.1 ≤ k then
            c₂ * μ (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) else 0)
        refine ⟨F, ?_⟩
        change cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) h2k)
          (torusCupProduct (powerLattice L 2) 2 (2 * k) (δ 0)
            (torusIterCupProduct (powerLattice L 2) k (δ ∘ Fin.succ))) = _
        rw [hd0, hμ]
        simp only [torusCupProduct_add_left, torusCupProduct_csmul_left,
          cohom_cast_add (powerLattice L 2) h2k, cohom_cast_csmul (powerLattice L 2) h2k]
        simp only [torusCupProduct_sum_right, torusCupProduct_csmul_right,
          cohom_cast_sum (powerLattice L 2) h2k, cohom_cast_csmul (powerLattice L 2) h2k]
        have hterm0 :
            (c₀ : ℂ) • (∑ p ∈ canMonIndexSet k, (μ p : ℂ) •
              cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) h2k)
                (torusCupProduct (powerLattice L 2) 2 (2 * k) (factorThetaClass L R 2 0)
                  (canMonomial L R k p.1.1 p.2.1))) =
            ∑ q ∈ canMonIndexSet (k + 1),
              ((if h0 : 1 ≤ q.1.1 ∧ q.1.1 - 1 + q.2.1 ≤ k then
                c₀ * μ (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1, by omega⟩) else 0 : ℝ) : ℂ) •
                canMonomial L R (k + 1) q.1.1 q.2.1 := by
          rw [Finset.smul_sum]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not (canMonIndexSet (k + 1))
            (fun q => 1 ≤ q.1.1 ∧ q.1.1 - 1 + q.2.1 ≤ k)]
          have hzero_part :
              (∑ q ∈ (canMonIndexSet (k + 1)).filter
                (fun q => ¬(1 ≤ q.1.1 ∧ q.1.1 - 1 + q.2.1 ≤ k)),
                ((if h0 : 1 ≤ q.1.1 ∧ q.1.1 - 1 + q.2.1 ≤ k then
                  c₀ * μ (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1, by omega⟩) else 0 : ℝ) : ℂ) •
                  canMonomial L R (k + 1) q.1.1 q.2.1) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hn := (Finset.mem_filter.mp hq).2
            simp [hn]
          rw [hzero_part, add_zero]
          refine Finset.sum_bij
            (fun q hq =>
              have h := (Finset.mem_filter.mp hq).2
              (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1, by omega⟩))
            ?_ ?_ ?_ ?_
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            simp [canMonIndexSet, h.2]
          · intro q₁ hq₁ q₂ hq₂ heq
            have h₁ := (Finset.mem_filter.mp hq₁).2
            have h₂ := (Finset.mem_filter.mp hq₂).2
            have ha := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.1) heq
            have hb := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.2.1) heq
            dsimp at ha hb
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext hb)
          · intro p hp
            have hp_le : p.1.1 + p.2.1 ≤ k := (Finset.mem_filter.mp hp).2
            refine ⟨(⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩), ?_, ?_⟩
            · simp [canMonIndexSet]; omega
            · exact Prod.ext (Fin.ext (by simp)) (Fin.ext rfl)
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            rw [dite_eq_left h, cup_canMonomial_theta0]
            have hqa : q.1.1 - 1 + 1 = q.1.1 := by omega
            rw [hqa, Complex.ofReal_mul, smul_smul]
        have hterm1 :
            (c₁ : ℂ) • (∑ p ∈ canMonIndexSet k, (μ p : ℂ) •
              cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) h2k)
                (torusCupProduct (powerLattice L 2) 2 (2 * k) (factorThetaClass L R 2 1)
                  (canMonomial L R k p.1.1 p.2.1))) =
            ∑ q ∈ canMonIndexSet (k + 1),
              ((if h1 : 1 ≤ q.2.1 ∧ q.1.1 + (q.2.1 - 1) ≤ k then
                c₁ * μ (⟨q.1.1, by omega⟩, ⟨q.2.1 - 1, by omega⟩) else 0 : ℝ) : ℂ) •
                canMonomial L R (k + 1) q.1.1 q.2.1 := by
          rw [Finset.smul_sum]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not (canMonIndexSet (k + 1))
            (fun q => 1 ≤ q.2.1 ∧ q.1.1 + (q.2.1 - 1) ≤ k)]
          have hzero_part :
              (∑ q ∈ (canMonIndexSet (k + 1)).filter
                (fun q => ¬(1 ≤ q.2.1 ∧ q.1.1 + (q.2.1 - 1) ≤ k)),
                ((if h1 : 1 ≤ q.2.1 ∧ q.1.1 + (q.2.1 - 1) ≤ k then
                  c₁ * μ (⟨q.1.1, by omega⟩, ⟨q.2.1 - 1, by omega⟩) else 0 : ℝ) : ℂ) •
                  canMonomial L R (k + 1) q.1.1 q.2.1) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hn := (Finset.mem_filter.mp hq).2
            simp [hn]
          rw [hzero_part, add_zero]
          refine Finset.sum_bij
            (fun q hq =>
              have h := (Finset.mem_filter.mp hq).2
              (⟨q.1.1, by omega⟩, ⟨q.2.1 - 1, by omega⟩))
            ?_ ?_ ?_ ?_
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            simp [canMonIndexSet, h.2]
          · intro q₁ hq₁ q₂ hq₂ heq
            have h₁ := (Finset.mem_filter.mp hq₁).2
            have h₂ := (Finset.mem_filter.mp hq₂).2
            have ha := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.1) heq
            have hb := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.2.1) heq
            dsimp at ha hb
            exact Prod.ext (Fin.ext ha) (Fin.ext (by omega))
          · intro p hp
            have hp_le : p.1.1 + p.2.1 ≤ k := (Finset.mem_filter.mp hp).2
            refine ⟨(⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩), ?_, ?_⟩
            · simp [canMonIndexSet]; omega
            · exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            rw [dite_eq_left h, cup_canMonomial_theta1 L R hB h.2]
            have hqb : q.2.1 - 1 + 1 = q.2.1 := by omega
            rw [hqb, Complex.ofReal_mul, smul_smul]
        have hterm2 :
            (c₂ : ℂ) • (∑ p ∈ canMonIndexSet k, (μ p : ℂ) •
              cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) h2k)
                (torusCupProduct (powerLattice L 2) 2 (2 * k) (poincareCrossClass L R 2 0 1)
                  (canMonomial L R k p.1.1 p.2.1))) =
            ∑ q ∈ canMonIndexSet (k + 1),
              ((if h2 : q.1.1 + q.2.1 ≤ k then
                c₂ * μ (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) else 0 : ℝ) : ℂ) •
                canMonomial L R (k + 1) q.1.1 q.2.1 := by
          rw [Finset.smul_sum]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not (canMonIndexSet (k + 1))
            (fun q => q.1.1 + q.2.1 ≤ k)]
          have hzero_part :
              (∑ q ∈ (canMonIndexSet (k + 1)).filter (fun q => ¬(q.1.1 + q.2.1 ≤ k)),
                ((if h2 : q.1.1 + q.2.1 ≤ k then
                  c₂ * μ (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) else 0 : ℝ) : ℂ) •
                  canMonomial L R (k + 1) q.1.1 q.2.1) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hn := (Finset.mem_filter.mp hq).2
            simp [hn]
          rw [hzero_part, add_zero]
          refine Finset.sum_bij
            (fun q hq =>
              have h := (Finset.mem_filter.mp hq).2
              (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩))
            ?_ ?_ ?_ ?_
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            simp [canMonIndexSet, h]
          · intro q₁ _ q₂ _ heq
            have ha := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.1) heq
            have hb := congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.2.1) heq
            exact Prod.ext (Fin.ext ha) (Fin.ext hb)
          · intro p hp
            have hp_le : p.1.1 + p.2.1 ≤ k := (Finset.mem_filter.mp hp).2
            refine ⟨(⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩), ?_, ?_⟩
            · simp [canMonIndexSet]; omega
            · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
          · intro q hq
            have h := (Finset.mem_filter.mp hq).2
            rw [dite_eq_left h, cup_canMonomial_cross L R hB h, Complex.ofReal_mul, smul_smul]
        rw [hterm0, hterm1, hterm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp [F]
        simp only [add_smul]
  intro k α hα
  obtain ⟨m, c, δ, hδ, rfl⟩ := hα
  choose μ hμ using fun r : Fin m => hsingle k (δ r) (hδ r)
  refine ⟨fun p => ∑ r : Fin m, c r * μ r p, ?_⟩
  simp_rw [hμ, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => by rw [Complex.ofReal_mul, smul_smul]

/-! ### Exact `hermiteSymBlock` formula on canonical monomials, `θ₀`-shift, and injectivity -/

private def canMonSlotVal (a b : ℕ) {k : ℕ} (S T : Finset (Fin k)) (n m : Fin k) : ℝ :=
  if n.1 < a then
    if m ∈ S ∧ m ∈ T then 1 else 0
  else if n.1 < a + b then
    if m ∉ S ∧ m ∉ T then 1 else 0
  else
    if (m ∈ S ∧ m ∉ T) ∨ (m ∉ S ∧ m ∈ T) then 1 else 0

private theorem canMonSlotVal_eq_one_or_zero (a b : ℕ) {k : ℕ}
    (S T : Finset (Fin k)) (n m : Fin k) :
    canMonSlotVal a b S T n m = 1 ∨ canMonSlotVal a b S T n m = 0 := by
  unfold canMonSlotVal
  split_ifs <;> simp

/-- **Exact Anti-Diagonal Binomial Formula for `hermiteSymBlock` on Canonical Monomials**:
For `a + b ≤ k ≤ g` and `c = k - (a + b)`, `hermiteSymBlock L hkg u (θ₀^a ⌣ θ₁^b ⌣ λ_{0,1}^c) i j`
equals `k! * c.choose (i - a)` when `a ≤ i ≤ a + c` and `i + j = 2 * a + c`, and `0` otherwise. -/
theorem hermiteSymBlock_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {a b : ℕ} (hab : a + b ≤ k) (i j : Fin (k + 1)) :
    hermiteSymBlock L hkg u (canMonomial L R k a b) i j =
      if a ≤ i.1 ∧ i.1 ≤ a + (k - (a + b)) ∧ i.1 + j.1 = 2 * a + (k - (a + b)) then
        (Nat.factorial k : ℝ) * (Nat.choose (k - (a + b)) (i.1 - a) : ℝ)
      else 0 := by
  have hspan (n : Fin k) : canMonTuple L R (k := k) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  have hh11 (n : Fin k) (S T : Finset (Fin k)) (r₁ r₂ : Fin k) :
      h11Form (powerLattice L 2) (canMonTuple L R (k := k) a b n)
        (symTupleForSubset hkg u S r₁) (symTupleForSubset hkg u T r₂) =
      if r₁ = r₂ then (canMonSlotVal a b S T n r₁ : ℂ) else 0 := by
    unfold canMonTuple
    by_cases hn1 : n.1 < a
    · rw [ite_eq_left hn1, h11Form_factorTheta L R u hu 2 0,
        factorHerm_symTupleForSubset hkg u S T r₁ r₂]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;> simp [canMonSlotVal, hn1, hS, hT]
      · simp [hr]
    · rw [ite_eq_right hn1]
      by_cases hn2 : n.1 < a + b
      · rw [ite_eq_left hn2, h11Form_factorTheta L R u hu 2 1,
          factorHerm_symTupleForSubset hkg u S T r₁ r₂]
        by_cases hr : r₁ = r₂
        · subst hr
          by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;>
            simp [canMonSlotVal, hn1, hn2, hS, hT]
        · simp [hr]
      · rw [ite_eq_right hn2, h11Form_poincareCross L R u hu 2 0 1,
          factorHerm_symTupleForSubset hkg u S T r₁ r₂,
          factorHerm_symTupleForSubset hkg u S T r₁ r₂]
        by_cases hr : r₁ = r₂
        · subst hr
          by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;>
            simp [canMonSlotVal, hn1, hn2, hS, hT]
        · simp [hr]
  have hpair (S T : Finset (Fin k)) :
      iterPairContraction k (symTupleForSubset hkg u S) (symTupleForSubset hkg u T)
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (canMonomial L R k a b)) =
      ((∑ σ : Equiv.Perm (Fin k),
        ∏ n : Fin k, canMonSlotVal a b S T n (σ n) : ℝ) : ℂ) := by
    unfold canMonomial
    rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) k _ hspan]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single σ]
    · have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp only [hh11, ↓reduceIte, smul_smul, hsq, one_zsmul, Complex.ofReal_prod]
    · intro τ _ hτσ
      have hex : ∃ m : Fin k, σ m ≠ τ m := by
        by_contra hall; push Not at hall; exact hτσ (Equiv.ext hall).symm
      obtain ⟨m, hm⟩ := hex
      have hz :
          (∏ n : Fin k, h11Form (powerLattice L 2) (canMonTuple L R (k := k) a b n)
            (symTupleForSubset hkg u S (σ n)) (symTupleForSubset hkg u T (τ n))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hh11, ite_eq_right hm])
      rw [hz, smul_zero, smul_zero]
    · simp
  unfold hermiteSymBlock
  simp_rw [hpair, ← Complex.ofReal_sum, Complex.ofReal_re]
  conv_lhs =>
    arg 2; ext S
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  let goodST (S' T' : Finset (Fin k)) : Prop := ∀ n : Fin k, canMonSlotVal a b S' T' n n = 1
  classical
  have hper_sigma (σ : Equiv.Perm (Fin k)) :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
       ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
        ∏ n : Fin k, canMonSlotVal a b S T n (σ n)) =
      ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i.1),
       ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j.1),
        if goodST S' T' then (1 : ℝ) else 0 := by
    let mapPerm : Finset (Fin k) ≃ Finset (Fin k) :=
      { toFun := fun S => S.map σ.toEmbedding
        invFun := fun S => S.map σ.symm.toEmbedding
        left_inv := fun S => by ext x; simp
        right_inv := fun S => by ext x; simp }
    have hreindex (d : ℕ) (f : Finset (Fin k) → ℝ) :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = d), f S) =
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = d),
            f (mapPerm S') := by
      refine Finset.sum_bij (fun S _ => mapPerm.symm S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm,
          Equiv.coe_fn_symm_mk, Finset.card_map] at hS ⊢
        exact hS
      · intro S₁ _ S₂ _ h; exact mapPerm.symm.injective h
      · intro S' hS'
        refine ⟨mapPerm S', ?_, mapPerm.symm_apply_apply S'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPerm,
          Equiv.coe_fn_mk, Finset.card_map] at hS' ⊢
        exact hS'
      · intro S _; rw [mapPerm.apply_symm_apply]
    rw [hreindex i.1]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [hreindex j.1]
    refine Finset.sum_congr rfl fun T' _ => ?_
    have hslot (n : Fin k) :
        canMonSlotVal a b (mapPerm S') (mapPerm T') n (σ n) = canMonSlotVal a b S' T' n n := by
      unfold canMonSlotVal
      simp [mapPerm]
    simp_rw [hslot]
    by_cases hgood : goodST S' T'
    · rw [ite_eq_left hgood]
      exact Finset.prod_eq_one fun n _ => hgood n
    · rw [ite_eq_right hgood]
      have hex : ∃ n : Fin k, canMonSlotVal a b S' T' n n ≠ 1 := by
        by_contra hall; push Not at hall; exact hgood hall
      obtain ⟨n, hn⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
      rcases canMonSlotVal_eq_one_or_zero a b S' T' n n with h1 | h0
      · exact absurd h1 hn
      · exact h0
  simp_rw [hper_sigma]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  let A₀ : Finset (Fin k) := Finset.univ.filter (fun n : Fin k => n.1 < a)
  let C₀ : Finset (Fin k) := Finset.univ.filter (fun n : Fin k => a + b ≤ n.1)
  have hdisjAC : Disjoint A₀ C₀ :=
    Finset.disjoint_left.mpr fun n hA hC => by
      simp only [A₀, C₀, Finset.mem_filter] at hA hC; omega
  have hcardA₀ : A₀.card = a := by
    let fA : Fin a → Fin k := fun m => ⟨m.1, by omega⟩
    have hEq : A₀ = Finset.univ.image fA := by
      ext n
      simp only [A₀, fA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hn => ⟨⟨n.1, hn⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ => by rw [← hm]; exact m.2⟩
    rw [hEq, Finset.card_image_of_injective Finset.univ (f := fA)
        (fun m₁ m₂ h => Fin.ext (by simpa [fA] using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hcardC₀ : C₀.card = k - (a + b) := by
    let fC : Fin (k - (a + b)) → Fin k := fun m => ⟨a + b + m.1, by omega⟩
    have hEq : C₀ = Finset.univ.image fC := by
      ext n
      simp only [C₀, fC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hn => ⟨⟨n.1 - (a + b), by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
      rintro ⟨m, hm⟩; rw [← hm]; dsimp; omega
    rw [hEq, Finset.card_image_of_injective Finset.univ (f := fC)
        (fun m₁ m₂ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [fC] at this; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hgood_decomp (S' T' : Finset (Fin k)) (hg : goodST S' T') :
      S' = A₀ ∪ (S' ∩ C₀) ∧ T' = A₀ ∪ (C₀ \ (S' ∩ C₀)) := by
    refine ⟨?_, ?_⟩
    · ext n
      have hn := hg n
      simp only [A₀, C₀, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h1 : n.1 < a
      · simp [canMonSlotVal, h1] at hn; simp [h1, hn.1]
      · by_cases h2 : n.1 < a + b
        · simp [canMonSlotVal, h1, h2] at hn
          have h3 : ¬(a + b ≤ n.1) := by omega
          simp [h1, h3, hn.1]
        · have h3 : a + b ≤ n.1 := by omega
          simp [h1, h3]
    · ext n
      have hn := hg n
      simp only [A₀, C₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : n.1 < a
      · simp [canMonSlotVal, h1] at hn; simp [h1, hn.2]
      · by_cases h2 : n.1 < a + b
        · simp [canMonSlotVal, h1, h2] at hn
          have h3 : ¬(a + b ≤ n.1) := by omega
          simp [h1, h3, hn.2]
        · have h3 : a + b ≤ n.1 := by omega
          by_cases hS : n ∈ S' <;> by_cases hT : n ∈ T' <;>
            simp [canMonSlotVal, h1, h2, h3, hS, hT] at hn ⊢
  have hgood_mk (U : Finset (Fin k)) (hU : U ⊆ C₀) :
      goodST (A₀ ∪ U) (A₀ ∪ (C₀ \ U)) ∧
        (A₀ ∪ U) ∩ C₀ = U ∧
        (A₀ ∪ U).card = a + U.card ∧
        (A₀ ∪ (C₀ \ U)).card + U.card = a + (k - (a + b)) := by
    have hdU : Disjoint A₀ U := Disjoint.mono_right hU hdisjAC
    have hdCU : Disjoint A₀ (C₀ \ U) := Disjoint.mono_right Finset.sdiff_subset hdisjAC
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      unfold canMonSlotVal
      by_cases h1 : n.1 < a
      · have hA : n ∈ A₀ := by simp [A₀, h1]
        simp [h1, hA]
      · by_cases h2 : n.1 < a + b
        · have hnA : n ∉ A₀ := by simp [A₀, h1]
          have hnC : n ∉ C₀ := by simp [C₀]; omega
          have hnU : n ∉ U := fun h => hnC (hU h)
          simp [h1, h2, hnA, hnC, hnU]
        · have hnA : n ∉ A₀ := by simp [A₀, h1]
          have hC : n ∈ C₀ := by simp [C₀]; omega
          by_cases hnU : n ∈ U <;> simp [h1, h2, hnA, hC, hnU]
    · ext n
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨hAU, hC⟩ => ?_, fun hnU => ⟨Or.inr hnU, hU hnU⟩⟩
      rcases hAU with hA | hnU
      · exact False.elim (Finset.disjoint_left.mp hdisjAC hA hC)
      · exact hnU
    · rw [Finset.card_union_of_disjoint hdU, hcardA₀]
    · rw [Finset.card_union_of_disjoint hdCU, hcardA₀]
      have hsd := Finset.card_sdiff_add_card_eq_card hU
      rw [hcardC₀] at hsd
      omega
  let P : Finset (Finset (Fin k)) :=
    (Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i.1)).filter
      (fun S' => ∃ T' : Finset (Fin k), T'.card = j.1 ∧ goodST S' T')
  have hsum_eq_P :
      (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i.1),
       ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j.1),
        if goodST S' T' then (1 : ℝ) else 0) = (P.card : ℝ) := by
    have hinner (S' : Finset (Fin k)) :
        (∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j.1),
          if goodST S' T' then (1 : ℝ) else 0) =
        if ∃ T' : Finset (Fin k), T'.card = j.1 ∧ goodST S' T' then 1 else 0 := by
      by_cases hex : ∃ T' : Finset (Fin k), T'.card = j.1 ∧ goodST S' T'
      · rw [ite_eq_left hex]
        obtain ⟨T₀, hT₀card, hT₀good⟩ := hex
        rw [Finset.sum_eq_single T₀]
        · rw [ite_eq_left hT₀good]
        · intro T' _ hne
          refine ite_eq_right fun hg' => hne ?_
          rw [(hgood_decomp S' T' hg').2, (hgood_decomp S' T₀ hT₀good).2]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hT₀card⟩))
      · rw [ite_eq_right hex]
        refine Finset.sum_eq_zero fun T' hT' => ite_eq_right fun hg' =>
          hex ⟨T', (Finset.mem_filter.mp hT').2, hg'⟩
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq_P]
  by_cases hcond : a ≤ i.1 ∧ i.1 ≤ a + (k - (a + b)) ∧ i.1 + j.1 = 2 * a + (k - (a + b))
  · rw [ite_eq_left hcond]
    congr 1
    have hP_eq : P = (Finset.powersetCard (i.1 - a) C₀).image (fun U => A₀ ∪ U) := by
      ext S'
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · rintro ⟨hScard, T', hTcard, hg⟩
        obtain ⟨hS_eq, _⟩ := hgood_decomp S' T' hg
        have hUsub : S' ∩ C₀ ⊆ C₀ := Finset.inter_subset_right
        obtain ⟨_, _, hAUcard, _⟩ := hgood_mk (S' ∩ C₀) hUsub
        rw [← hS_eq, hScard] at hAUcard
        exact ⟨S' ∩ C₀, ⟨hUsub, by omega⟩, hS_eq.symm⟩
      · rintro ⟨U, ⟨hUsub, hUcard⟩, rfl⟩
        obtain ⟨hg, _, hScard, hTsum⟩ := hgood_mk U hUsub
        refine ⟨by omega, A₀ ∪ (C₀ \ U), by omega, hg⟩
    have hinj : Set.InjOn (fun U : Finset (Fin k) => A₀ ∪ U)
        (Finset.powersetCard (i.1 - a) C₀ : Set (Finset (Fin k))) := by
      intro U₁ hU₁ U₂ hU₂ hEq
      dsimp only at hEq
      have hsub₁ : U₁ ⊆ C₀ := (Finset.mem_powersetCard.mp hU₁).1
      have hsub₂ : U₂ ⊆ C₀ := (Finset.mem_powersetCard.mp hU₂).1
      rw [← (hgood_mk U₁ hsub₁).2.1, ← (hgood_mk U₂ hsub₂).2.1, hEq]
    rw [hP_eq, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hcardC₀]
  · rw [ite_eq_right hcond]
    have hP_empty : P = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun S' hS' => hcond ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      obtain ⟨hScard, T', hTcard, hg⟩ := hS'
      obtain ⟨hS_eq, hT_eq⟩ := hgood_decomp S' T' hg
      have hUsub : S' ∩ C₀ ⊆ C₀ := Finset.inter_subset_right
      have hUle : (S' ∩ C₀).card ≤ k - (a + b) :=
        hcardC₀ ▸ Finset.card_le_card hUsub
      obtain ⟨_, _, hAUcard, hATUsum⟩ := hgood_mk (S' ∩ C₀) hUsub
      rw [← hS_eq, hScard] at hAUcard
      rw [← hT_eq, hTcard] at hATUsum
      omega
    rw [hP_empty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- **Single `θ₀`-Cup Shift Formula for `hermiteSymBlock`**:
Cupping `α ∈ CanonicalCycleSpace L R 2 k` with `factorThetaClass L R 2 0` shifts `hermiteSymBlock`
down-right by `(1, 1)` and multiplies by `k + 1`. -/
theorem hermiteSymBlock_cup_factorTheta0
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk1 : k + 1 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R 2 k) (i j : Fin (k + 2)) :
    hermiteSymBlock L hk1 u
      (cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
          (by omega : 2 + 2 * k = 2 * (k + 1)))
        (torusCupProduct (powerLattice L 2) 2 (2 * k) (factorThetaClass L R 2 0) α)) i j =
      if hi : 1 ≤ i.1 then
        if hj : 1 ≤ j.1 then
          ((k + 1 : ℝ) *
            hermiteSymBlock L (Nat.le_of_succ_le hk1) u α ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)
        else 0
      else 0 := by
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  have hkg : k ≤ g := Nat.le_of_succ_le hk1
  have hmon (a b : ℕ) (hab : a + b ≤ k) :
      hermiteSymBlock L hk1 u (canMonomial L R (k + 1) (a + 1) b) i j =
        if hi : 1 ≤ i.1 then
          if hj : 1 ≤ j.1 then
            ((k + 1 : ℝ) *
              hermiteSymBlock L hkg u (canMonomial L R k a b)
                ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)
          else 0
        else 0 := by
    have hab1 : (a + 1) + b ≤ k + 1 := by omega
    rw [hermiteSymBlock_canMonomial L R hk1 hB u hu hab1 i j]
    have hc : k + 1 - (a + 1 + b) = k - (a + b) := by omega
    by_cases hi : 1 ≤ i.1
    · simp only [hi, ↓reduceDIte]
      by_cases hj : 1 ≤ j.1
      · simp only [hj, ↓reduceDIte]
        rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab
          ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
        dsimp only
        have hiff :
            (a + 1 ≤ i.1 ∧ i.1 ≤ a + 1 + (k + 1 - (a + 1 + b)) ∧
              i.1 + j.1 = 2 * (a + 1) + (k + 1 - (a + 1 + b))) ↔
            (a ≤ i.1 - 1 ∧ i.1 - 1 ≤ a + (k - (a + b)) ∧
              (i.1 - 1) + (j.1 - 1) = 2 * a + (k - (a + b))) := by omega
        by_cases hcond : a ≤ i.1 - 1 ∧ i.1 - 1 ≤ a + (k - (a + b)) ∧
            (i.1 - 1) + (j.1 - 1) = 2 * a + (k - (a + b))
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, hc]
          have hsub : i.1 - (a + 1) = i.1 - 1 - a := by omega
          rw [hsub, Nat.factorial_succ]
          push_cast
          ring
        · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
      · simp only [hj, ↓reduceDIte]
        refine ite_eq_right fun hcond => ?_
        omega
    · simp only [hi, ↓reduceDIte]
      refine ite_eq_right fun hcond => ?_
      omega
  obtain ⟨μ, rfl⟩ := canonicalCycle_eq_sum_canMonomial L R hB k hα
  simp only [torusCupProduct_sum_right, torusCupProduct_csmul_right,
    cohom_cast_sum (powerLattice L 2) h2k, cohom_cast_csmul (powerLattice L 2) h2k,
    cup_canMonomial_theta0]
  rw [hermiteSymBlock_sum, Matrix.sum_apply]
  have hterm (p : Fin (k + 1) × Fin (k + 1)) (hp : p ∈ canMonIndexSet k) :
      hermiteSymBlock L hk1 u
        ((μ p : ℂ) • canMonomial L R (k + 1) (p.1.1 + 1) p.2.1) i j =
      if hi : 1 ≤ i.1 then
        if hj : 1 ≤ j.1 then
          (k + 1 : ℝ) * (μ p *
            hermiteSymBlock L hkg u (canMonomial L R k p.1.1 p.2.1)
              ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)
        else 0
      else 0 := by
    have hab : p.1.1 + p.2.1 ≤ k := (Finset.mem_filter.mp hp).2
    rw [hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul, hmon p.1.1 p.2.1 hab]
    by_cases hi : 1 ≤ i.1
    · by_cases hj : 1 ≤ j.1 <;> simp [hi, hj, mul_left_comm]
    · simp [hi]
  rw [Finset.sum_congr rfl hterm]
  by_cases hi : 1 ≤ i.1
  · simp only [hi, ↓reduceDIte]
    by_cases hj : 1 ≤ j.1
    · simp only [hj, ↓reduceDIte, ← Finset.mul_sum]
      congr 1
      rw [hermiteSymBlock_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul]
    · simp [hj]
  · simp [hi]

/-- Iterated `(k - k₀)`-fold cup product `(factorThetaClass L R 2 0)^{k - k₀} ⌣ α` landing directly
in degree `2 * k` for `k₀ ≤ k`. -/
def cupFactorTheta0To
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k₀ : ℕ) (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k₀)) :
    (k : ℕ) → TorusDeRhamCohomology (powerLattice L 2) (2 * k)
  | 0 =>
      if h : 0 = k₀ then
        cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (by omega)) α
      else 0
  | k + 1 =>
      if h : k + 1 = k₀ then
        cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (by omega)) α
      else
        cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
            (by omega : 2 + 2 * k = 2 * (k + 1)))
          (torusCupProduct (powerLattice L 2) 2 (2 * k)
            (factorThetaClass L R 2 0) (cupFactorTheta0To L R k₀ α k))

theorem cupFactorTheta0To_self
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k₀ : ℕ) (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k₀)) :
    cupFactorTheta0To L R k₀ α k₀ = α := by
  cases k₀ <;> simp [cupFactorTheta0To]

theorem cupFactorTheta0To_succ
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {k₀ k : ℕ} (hk : k₀ ≤ k)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k₀)) :
    cupFactorTheta0To L R k₀ α (k + 1) =
      cast (congrArg (TorusDeRhamCohomology (powerLattice L 2))
          (by omega : 2 + 2 * k = 2 * (k + 1)))
        (torusCupProduct (powerLattice L 2) 2 (2 * k)
          (factorThetaClass L R 2 0) (cupFactorTheta0To L R k₀ α k)) := by
  have hne : ¬(k + 1 = k₀) := by omega
  simp [cupFactorTheta0To, hne]

theorem cupFactorTheta0To_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {k₀ k : ℕ} (hk : k₀ ≤ k)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k₀)}
    (hα : α ∈ CanonicalCycleSpace L R 2 k₀) :
    cupFactorTheta0To L R k₀ α k ∈ CanonicalCycleSpace L R 2 k := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [cupFactorTheta0To_self]
      exact hα
  | succ k hk ih =>
      rw [cupFactorTheta0To_succ L R hk α]
      exact canonicalDivisor_cup_canonicalCycle L R 2 k
        (factorThetaClass_mem_canonicalDivisorSpace L R 2 0) ih

theorem cupFactorTheta0To_mem_strongCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k₀ k : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g))) (hk : k₀ ≤ k)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k₀)}
    (hα : α ∈ StrongCanonicalCone L R 2 k₀) :
    cupFactorTheta0To L R k₀ α k ∈ StrongCanonicalCone L R 2 k := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [cupFactorTheta0To_self]
      exact hα
  | succ k hk ih =>
      rw [cupFactorTheta0To_succ L R hk α]
      exact canonicalPsef1_cup_strongCanonical L R 2 k
        (factorThetaClass_mem_canonicalPsef1 L R hB 2 0) ih

/-- **Iterated `θ₀^{k - k₀}`-Cup Shift Formula for `hermiteSymBlock`**:
Cupping `α ∈ CanonicalCycleSpace L R 2 k₀` with `θ₀^{k - k₀}` (`k₀ ≤ k ≤ g`) shifts
`hermiteSymBlock` into the bottom-right `(k₀ + 1) × (k₀ + 1)` block starting at `(k - k₀, k - k₀)`
with factor `k! / k₀!`. -/
theorem hermiteSymBlock_cupFactorTheta0To
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k₀ k : ℕ} (hk : k₀ ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k₀)}
    (hα : α ∈ CanonicalCycleSpace L R 2 k₀) (i j : Fin (k + 1)) :
    hermiteSymBlock L hkg u (cupFactorTheta0To L R k₀ α k) i j =
      if hi : k - k₀ ≤ i.1 then
        if hj : k - k₀ ≤ j.1 then
          (((Nat.factorial k : ℝ) / (Nat.factorial k₀ : ℝ)) *
            hermiteSymBlock L (Nat.le_trans hk hkg) u α
              ⟨i.1 - (k - k₀), by omega⟩ ⟨j.1 - (k - k₀), by omega⟩)
        else 0
      else 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
      have hfac : (Nat.factorial k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₀)
      simp [cupFactorTheta0To_self, div_self hfac]
  | succ k hk ih =>
      have hk_le : k ≤ g := Nat.le_of_succ_le hkg
      have hmem : cupFactorTheta0To L R k₀ α k ∈ CanonicalCycleSpace L R 2 k :=
        cupFactorTheta0To_mem_canonicalCycleSpace L R hk hα
      rw [cupFactorTheta0To_succ L R hk α,
        hermiteSymBlock_cup_factorTheta0 L R hkg hB u hu hmem i j]
      by_cases hi1 : 1 ≤ i.1
      · simp only [hi1, ↓reduceDIte]
        by_cases hj1 : 1 ≤ j.1
        · simp only [hj1, ↓reduceDIte]
          rw [ih hk_le ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
          dsimp only
          by_cases him : k + 1 - k₀ ≤ i.1
          · have him' : k - k₀ ≤ i.1 - 1 := by omega
            simp only [him, him', ↓reduceDIte]
            by_cases hjm : k + 1 - k₀ ≤ j.1
            · have hjm' : k - k₀ ≤ j.1 - 1 := by omega
              simp only [hjm, hjm', ↓reduceDIte]
              have hisub :
                  (⟨i.1 - 1 - (k - k₀), by omega⟩ : Fin (k₀ + 1)) =
                    ⟨i.1 - (k + 1 - k₀), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hjsub :
                  (⟨j.1 - 1 - (k - k₀), by omega⟩ : Fin (k₀ + 1)) =
                    ⟨j.1 - (k + 1 - k₀), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hisub, hjsub, Nat.factorial_succ]
              push_cast
              ring
            · have hjm' : ¬(k - k₀ ≤ j.1 - 1) := by omega
              simp [hjm, hjm']
          · have him' : ¬(k - k₀ ≤ i.1 - 1) := by omega
            simp [him, him']
        · have hjm : ¬(k + 1 - k₀ ≤ j.1) := by omega
          by_cases him : k + 1 - k₀ ≤ i.1 <;> simp [hj1, him, hjm]
      · have him : ¬(k + 1 - k₀ ≤ i.1) := by omega
        simp [hi1, him]

/-- **Kernel Vanishing of `hermiteSymBlock` on `CanonicalCycleSpace L R 2 k` (`k ≤ g`)**:
`hermiteSymBlock L hkg u α = 0 ↔ α = 0` for every `α ∈ CanonicalCycleSpace L R 2 k`. -/
theorem hermiteSymBlock_eq_zero_iff_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R 2 k) :
    hermiteSymBlock L hkg u α = 0 ↔ α = 0 := by
  refine ⟨fun hzero => ?_, fun h0 => by rw [h0, hermiteSymBlock_zero]⟩
  obtain ⟨μ, rfl⟩ := canonicalCycle_eq_sum_canMonomial L R hB k hα
  have hEntry (i j : Fin (k + 1)) :
      (∑ p ∈ canMonIndexSet k,
        μ p * hermiteSymBlock L hkg u (canMonomial L R k p.1.1 p.2.1) i j) = 0 := by
    have h := congrFun (congrFun hzero i) j
    rw [hermiteSymBlock_sum, Matrix.sum_apply] at h
    simpa only [hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      using h
  have hμ_zero : ∀ n : ℕ, ∀ p ∈ canMonIndexSet k, p.1.1 = n → μ p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        rintro ⟨a₀, b₀⟩ hp₀ rfl
        have hab₀ : a₀.1 + b₀.1 ≤ k := (Finset.mem_filter.mp hp₀).2
        let i₀ : Fin (k + 1) := a₀
        let j₀ : Fin (k + 1) := ⟨k - b₀.1, by omega⟩
        have heval := hEntry i₀ j₀
        rw [Finset.sum_eq_single (a₀, b₀)] at heval
        · rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab₀ i₀ j₀] at heval
          have hc₀ : a₀.1 ≤ i₀.1 ∧ i₀.1 ≤ a₀.1 + (k - (a₀.1 + b₀.1)) ∧
              i₀.1 + j₀.1 = 2 * a₀.1 + (k - (a₀.1 + b₀.1)) := by
            dsimp [i₀, j₀]; omega
          rw [ite_eq_left hc₀] at heval
          have hsub0 : i₀.1 - a₀.1 = 0 := Nat.sub_self a₀.1
          rw [hsub0, Nat.choose_zero_right, Nat.cast_one, mul_one] at heval
          have hfac : (Nat.factorial k : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          exact (mul_eq_zero.mp heval).resolve_right hfac
        · rintro ⟨a, b⟩ hp hne
          have hab : a.1 + b.1 ≤ k := (Finset.mem_filter.mp hp).2
          rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab i₀ j₀]
          by_cases hcond : a.1 ≤ i₀.1 ∧ i₀.1 ≤ a.1 + (k - (a.1 + b.1)) ∧
              i₀.1 + j₀.1 = 2 * a.1 + (k - (a.1 + b.1))
          · dsimp [i₀, j₀] at hcond
            have hlt : a.1 < a₀.1 := by
              by_cases hea : a.1 = a₀.1
              · have heb : b.1 = b₀.1 := by omega
                exact False.elim (hne (Prod.ext (Fin.ext hea) (Fin.ext heb)))
              · omega
            rw [ih a.1 hlt (a, b) hp rfl, zero_mul]
          · rw [ite_eq_right hcond, mul_zero]
        · intro hnot
          exact False.elim (hnot hp₀)
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [hμ_zero p.1.1 p hp rfl, Complex.ofReal_zero, zero_smul]

/-- **Injectivity of `hermiteSymBlock` on `CanonicalCycleSpace L R 2 k` (`k ≤ g`)**
([Rempel `arXiv:1109.2483v2`, Proposition 4.6(a)](https://arxiv.org/abs/1109.2483)). -/
theorem hermiteSymBlock_injective_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α β : TorusDeRhamCohomology (powerLattice L 2) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R 2 k) (hβ : β ∈ CanonicalCycleSpace L R 2 k)
    (heq : hermiteSymBlock L hkg u α = hermiteSymBlock L hkg u β) :
    α = β := by
  have hsub0 : hermiteSymBlock L hkg u (α - β) = 0 := by
    rw [hermiteSymBlock_sub, heq, sub_self]
  exact sub_eq_zero.mp
    ((hermiteSymBlock_eq_zero_iff_on_canonical L R hkg hB u hu
      (canonicalCycleSpace_sub L R 2 k hα hβ)).mp hsub0)

end HermiteSymBlockCalculus

end

end TruthMines.Results.AbelianCyclePositivityCones
