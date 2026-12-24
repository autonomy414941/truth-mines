module

public import TruthMines.Results.CycleColoring.Cyclic
public import Mathlib.Algebra.Ring.Parity

/-!
# Positivity and proper-coloring support of the cyclic series

We express `cyc (p.cyclicSeries C) w` as a nonnegatively weighted sum of cyclic
traces `cycTr (B^k * eulerMat B) w` for an off-diagonal series matrix `B` whose
coefficients are nonnegative and supported on proper color paths.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

open Series

section ProperPaths

/-- A word `w` begins with `i` and `w ++ [j]` has no equal adjacent colors. -/
private def ProperPath {α : Type} (i j : α) (w : List α) : Prop :=
  w.head? = some i ∧ List.IsChain (· ≠ ·) (w ++ [j])

private theorem isChain_append_cons {α : Type} {R : α → α → Prop} :
    ∀ (u : List α) {k : α} {zs : List α},
      List.IsChain R (u ++ [k]) → List.IsChain R (k :: zs) → List.IsChain R (u ++ k :: zs)
  | [], _, _, _, h2 => h2
  | [a], _, _, h1, h2 => by
    simp only [List.singleton_append] at h1 ⊢
    exact List.IsChain.cons_cons (List.isChain_pair.mp h1) h2
  | a :: b :: u, k, zs, h1, h2 => by
    simp only [List.cons_append] at h1 ⊢
    cases h1 with
    | cons_cons hab htail =>
      exact List.IsChain.cons_cons hab (isChain_append_cons (b :: u) htail h2)

private theorem ProperPath.append {α : Type} {i k j : α} {u v : List α}
    (hu : ProperPath i k u) (hv : ProperPath k j v) :
    ProperPath i j (u ++ v) := by
  rcases u with _ | ⟨a, u'⟩
  · simp [ProperPath] at hu
  rcases v with _ | ⟨b, v'⟩
  · simp [ProperPath] at hv
  have ha : a = i := by simpa [ProperPath] using hu.1
  have hb : b = k := by simpa [ProperPath] using hv.1
  subst ha; subst hb
  refine ⟨rfl, ?_⟩
  have h1 : List.IsChain (· ≠ ·) ((a :: u') ++ [b]) := hu.2
  have h2 : List.IsChain (· ≠ ·) (b :: (v' ++ [j])) := by simpa using hv.2
  simpa [List.append_assoc] using isChain_append_cons (a :: u') h1 h2

private theorem not_isChain_ne_dup {α : Type} :
    ∀ (u : List α) (c : α) (v : List α), ¬ List.IsChain (· ≠ ·) (u ++ c :: c :: v)
  | [], _, _, h => (List.isChain_cons_cons.mp h).1 rfl
  | [_], c, v, h => not_isChain_ne_dup [] c v (List.isChain_cons_cons.mp h).2
  | _ :: b :: u, c, v, h => not_isChain_ne_dup (b :: u) c v (List.isChain_cons_cons.mp h).2

private theorem not_properPath_rot_dup {α : Type} (i c : α) (u : List α)
    {r : ℕ} (hr : r < (c :: c :: u).length) :
    ¬ ProperPath i i (rot r (c :: c :: u)) := by
  rcases r with _ | _ | r
  · rintro ⟨_, hch⟩
    exact not_isChain_ne_dup [] c (u ++ [i]) hch
  · rintro ⟨hhd, hch⟩
    have hrot : rot 1 (c :: c :: u) = c :: (u ++ [c]) := rfl
    rw [hrot] at hhd hch
    have hci : c = i := by simpa using hhd
    subst hci
    have hch' : List.IsChain (· ≠ ·) ((c :: u) ++ c :: c :: []) := by
      simpa only [List.cons_append, List.append_assoc, List.singleton_append,
        List.nil_append] using hch
    exact not_isChain_ne_dup (c :: u) c [] hch'
  · rintro ⟨_, hch⟩
    have hle : r + 1 ≤ (c :: u).length := by
      simp only [List.length_cons] at hr ⊢
      omega
    have hrot : rot (r + 2) (c :: c :: u) = u.drop r ++ c :: c :: u.take r := by
      simpa using rot_succ_cons_eq (k := r + 1) c hle
    rw [hrot] at hch
    have hch' : List.IsChain (· ≠ ·) (u.drop r ++ c :: c :: (u.take r ++ [i])) := by
      simpa only [List.append_assoc, List.cons_append] using hch
    exact not_isChain_ne_dup (u.drop r) c (u.take r ++ [i]) hch'

end ProperPaths

section MatrixTrace

private abbrev Mat (q : ℕ) := Fin q → Fin q → Series (Fin q)

private def matOne {q : ℕ} : Mat q := fun i j => if i = j then 1 else 0

private def matAdd {q : ℕ} (A B : Mat q) : Mat q := fun i j => A i j + B i j

private def matSub {q : ℕ} (A B : Mat q) : Mat q := fun i j => A i j - B i j

private def matSmul {q : ℕ} (c : ℝ) (A : Mat q) : Mat q := fun i j => c • A i j

private def matMul {q : ℕ} (A B : Mat q) : Mat q :=
  fun i j => ∑ k : Fin q, A i k * B k j

private def matPow {q : ℕ} (A : Mat q) : ℕ → Mat q
  | 0 => matOne
  | k + 1 => matMul A (matPow A k)

private def eulerMat {q : ℕ} (A : Mat q) : Mat q := fun i j => euler (A i j)

private def cycTr {q : ℕ} (A : Mat q) (w : List (Fin q)) : ℝ :=
  ∑ i : Fin q, cyc (A i i) w

private theorem matMul_assoc {q : ℕ} (A B C : Mat q) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem matOne_mul {q : ℕ} (A : Mat q) : matMul matOne A = A := by
  funext i j
  simp [matMul, matOne]

private theorem mul_matOne {q : ℕ} (A : Mat q) : matMul A matOne = A := by
  funext i j
  simp [matMul, matOne]

private theorem matMul_add {q : ℕ} (A B C : Mat q) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp [matMul, matAdd, mul_add, Finset.sum_add_distrib]

private theorem matMul_sub {q : ℕ} (A B C : Mat q) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp [matMul, matSub, mul_sub, Finset.sum_sub_distrib]

private theorem sub_matMul {q : ℕ} (A B C : Mat q) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp [matMul, matSub, sub_mul, Finset.sum_sub_distrib]

private theorem eulerMat_mul {q : ℕ} (A B : Mat q) :
    eulerMat (matMul A B) = matAdd (matMul (eulerMat A) B) (matMul A (eulerMat B)) := by
  funext i j
  simp [eulerMat, matMul, matAdd, map_sum, euler_mul, Finset.sum_add_distrib]

private theorem cycTr_add {q : ℕ} (A B : Mat q) (w : List (Fin q)) :
    cycTr (matAdd A B) w = cycTr A w + cycTr B w := by
  simp [cycTr, matAdd, cyc_add, Finset.sum_add_distrib]

private theorem cycTr_smul {q : ℕ} (c : ℝ) (A : Mat q) (w : List (Fin q)) :
    cycTr (matSmul c A) w = c * cycTr A w := by
  simp [cycTr, matSmul, cyc_smul, Finset.mul_sum]

private theorem cycTr_mul_comm {q : ℕ} (A B : Mat q) (w : List (Fin q)) :
    cycTr (matMul A B) w = cycTr (matMul B A) w := by
  unfold cycTr matMul
  simp only [cyc_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact cyc_mul_comm (A i j) (B j i) w

private structure InvPair {q : ℕ} (A A' : Mat q) : Prop where
  left : matMul A' A = matOne
  right : matMul A A' = matOne

private def matElog {q : ℕ} (A A' : Mat q) : Mat q := matMul A' (eulerMat A)

private theorem InvPair.mul {q : ℕ} {A A' B B' : Mat q}
    (hA : InvPair A A') (hB : InvPair B B') :
    InvPair (matMul A B) (matMul B' A') where
  left := by rw [matMul_assoc, ← matMul_assoc A' A B, hA.left, matOne_mul, hB.left]
  right := by rw [matMul_assoc, ← matMul_assoc B B' A', hB.right, matOne_mul, hA.right]

private theorem cycTr_matElog_mul {q : ℕ} {A A' B B' : Mat q}
    (hA : InvPair A A') (hB : InvPair B B') (w : List (Fin q)) :
    cycTr (matElog (matMul A B) (matMul B' A')) w =
      cycTr (matElog A A') w + cycTr (matElog B B') w := by
  unfold matElog
  rw [eulerMat_mul, matMul_add, cycTr_add]
  have h1 : cycTr (matMul (matMul B' A') (matMul (eulerMat A) B)) w =
      cycTr (matMul A' (eulerMat A)) w := by
    rw [← matMul_assoc (matMul B' A') (eulerMat A) B, cycTr_mul_comm _ B,
      ← matMul_assoc B (matMul B' A') (eulerMat A), ← matMul_assoc B B' A',
      hB.right, matOne_mul]
  have h2 : matMul (matMul B' A') (matMul A (eulerMat B)) = matMul B' (eulerMat B) := by
    rw [matMul_assoc, ← matMul_assoc A' A, hA.left, matOne_mul]
  rw [h1, h2]

private def diagMat {q : ℕ} (d : Fin q → Series (Fin q)) : Mat q :=
  fun i j => if i = j then d i else 0

private theorem invPair_diagMat {q : ℕ} {d : Fin q → Series (Fin q)}
    (hd : ∀ i, cf (d i) [] = 1) :
    InvPair (diagMat d) (diagMat fun i => (d i)⁻¹) where
  left := by
    funext i j
    simp only [matMul, diagMat, matOne]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      by_cases h : i = j
      · subst h; simp [inv_mul (hd i)]
      · simp [h]
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right := by
    funext i j
    simp only [matMul, diagMat, matOne]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      by_cases h : i = j
      · subst h; simp [mul_inv (hd i)]
      · simp [h]
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem cycTr_matElog_diagMat {q : ℕ} {d : Fin q → Series (Fin q)} :
    ∀ w : List (Fin q),
      cycTr (matElog (diagMat d) (diagMat fun i => (d i)⁻¹)) w =
        ∑ i : Fin q, cyc (elog (d i)) w := by
  intro w
  unfold cycTr matElog
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : (matMul (diagMat fun k => (d k)⁻¹) (eulerMat (diagMat d))) i i = elog (d i) := by
    simp only [matMul, diagMat, eulerMat]
    rw [Finset.sum_eq_single i]
    · simp [elog]
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]

private def rankOneMat {q : ℕ} (v : Fin q → Series (Fin q)) : Mat q :=
  fun i j => (if i = j then 1 else 0) + v i

private def rankOneInv {q : ℕ} (v : Fin q → Series (Fin q)) : Mat q :=
  fun i j => (if i = j then 1 else 0) - v i * (1 + ∑ r : Fin q, v r)⁻¹

private theorem invPair_rankOneMat {q : ℕ} {v : Fin q → Series (Fin q)}
    (hv : ∀ i, cf (v i) [] = 0) :
    InvPair (rankOneMat v) (rankOneInv v) := by
  set S : Series (Fin q) := ∑ r : Fin q, v r
  have hS : cf (1 + S) [] = 1 := by simp [S, hv]
  refine ⟨?_, ?_⟩
  · funext i j
    change (∑ k : Fin q, ((if i = k then (1 : Series (Fin q)) else 0) - v i * (1 + S)⁻¹) *
        ((if k = j then 1 else 0) + v k)) = matOne i j
    have hexp (k : Fin q) :
        ((if i = k then (1 : Series (Fin q)) else 0) - v i * (1 + S)⁻¹) *
          ((if k = j then 1 else 0) + v k) =
        (if i = k then 1 else 0) * (if k = j then 1 else 0) +
          (if i = k then 1 else 0) * v k -
          (v i * (1 + S)⁻¹) * (if k = j then 1 else 0) -
          (v i * (1 + S)⁻¹) * v k := by noncomm_ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : (∑ k : Fin q, (if i = k then (1 : Series (Fin q)) else 0) *
        (if k = j then 1 else 0)) = matOne i j := by
      change (matMul matOne matOne) i j = matOne i j
      rw [matOne_mul]
    have s2 : (∑ k : Fin q, (if i = k then (1 : Series (Fin q)) else 0) * v k) = v i := by
      simp
    have s3 : (∑ k : Fin q, (v i * (1 + S)⁻¹) * (if k = j then 1 else 0)) =
        v i * (1 + S)⁻¹ := by
      simp
    have s4 : (∑ k : Fin q, (v i * (1 + S)⁻¹) * v k) = (v i * (1 + S)⁻¹) * S := by
      rw [← Finset.mul_sum]
    rw [s1, s2, s3, s4]
    have hcancel : v i * (1 + S)⁻¹ + (v i * (1 + S)⁻¹) * S = v i := by
      calc v i * (1 + S)⁻¹ + (v i * (1 + S)⁻¹) * S
          = (v i * (1 + S)⁻¹) * (1 + S) := by noncomm_ring
        _ = v i := by rw [mul_assoc, inv_mul hS, mul_one]
    rw [sub_sub, hcancel, add_sub_cancel_right]
  · funext i j
    change (∑ k : Fin q, ((if i = k then (1 : Series (Fin q)) else 0) + v i) *
        ((if k = j then 1 else 0) - v k * (1 + S)⁻¹)) = matOne i j
    have hexp (k : Fin q) :
        ((if i = k then (1 : Series (Fin q)) else 0) + v i) *
          ((if k = j then 1 else 0) - v k * (1 + S)⁻¹) =
        (if i = k then 1 else 0) * (if k = j then 1 else 0) -
          (if i = k then 1 else 0) * (v k * (1 + S)⁻¹) +
          v i * (if k = j then 1 else 0) -
          v i * (v k * (1 + S)⁻¹) := by noncomm_ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : (∑ k : Fin q, (if i = k then (1 : Series (Fin q)) else 0) *
        (if k = j then 1 else 0)) = matOne i j := by
      change (matMul matOne matOne) i j = matOne i j
      rw [matOne_mul]
    have s2 : (∑ k : Fin q, (if i = k then (1 : Series (Fin q)) else 0) *
        (v k * (1 + S)⁻¹)) = v i * (1 + S)⁻¹ := by
      simp
    have s3 : (∑ k : Fin q, v i * (if k = j then 1 else 0)) = v i := by
      simp
    have s4 : (∑ k : Fin q, v i * (v k * (1 + S)⁻¹)) = v i * (S * (1 + S)⁻¹) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [s1, s2, s3, s4]
    have hcancel : v i * (1 + S)⁻¹ + v i * (S * (1 + S)⁻¹) = v i := by
      calc v i * (1 + S)⁻¹ + v i * (S * (1 + S)⁻¹)
          = v i * ((1 + S) * (1 + S)⁻¹) := by noncomm_ring
        _ = v i := by rw [mul_inv hS, mul_one]
    have hlin : matOne i j - v i * (1 + S)⁻¹ + v i - v i * (S * (1 + S)⁻¹) =
        matOne i j + v i - (v i * (1 + S)⁻¹ + v i * (S * (1 + S)⁻¹)) := by abel
    rw [hlin, hcancel, add_sub_cancel_right]

private theorem cycTr_matElog_rankOneMat {q : ℕ} {v : Fin q → Series (Fin q)}
    (hv : ∀ i, cf (v i) [] = 0) (w : List (Fin q)) :
    cycTr (matElog (rankOneMat v) (rankOneInv v)) w =
      cyc (elog (1 + ∑ r : Fin q, v r)) w := by
  set S : Series (Fin q) := ∑ r : Fin q, v r
  have hS : cf (1 + S) [] = 1 := by simp [S, hv]
  have hsum : ∑ i : Fin q, (matElog (rankOneMat v) (rankOneInv v)) i i = elog (1 + S) := by
    have hentry (i : Fin q) :
        (matElog (rankOneMat v) (rankOneInv v)) i i =
          euler (v i) - v i * ((1 + S)⁻¹ * euler S) := by
      unfold matElog matMul rankOneInv rankOneMat eulerMat
      have heul (k : Fin q) :
          euler ((if k = i then (1 : Series (Fin q)) else 0) + v k) = euler (v k) := by
        rw [map_add]
        split_ifs <;> simp
      simp_rw [heul, sub_mul]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ k : Fin q, (if i = k then (1 : Series (Fin q)) else 0) * euler (v k)) =
          euler (v i) := by simp
      have h2 : (∑ k : Fin q, v i * (1 + S)⁻¹ * euler (v k)) =
          v i * ((1 + S)⁻¹ * euler S) := by
        rw [← Finset.mul_sum, ← map_sum, mul_assoc]
      rw [h1, h2]
    simp_rw [hentry]
    rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul]
    have hid : 1 - S * (1 + S)⁻¹ = (1 + S)⁻¹ := by
      have e : (1 + S) * (1 + S)⁻¹ = 1 := mul_inv hS
      rw [add_mul, one_mul] at e
      exact (eq_sub_iff_add_eq.mpr e).symm
    calc euler S - S * ((1 + S)⁻¹ * euler S)
        = (1 - S * (1 + S)⁻¹) * euler S := by noncomm_ring
      _ = (1 + S)⁻¹ * euler (1 + S) := by rw [hid, map_add, euler_one, zero_add]
      _ = elog (1 + S) := rfl
  unfold cycTr
  rw [← cyc_sum, hsum]

private theorem matPow_comm {q : ℕ} (M : Mat q) (k : ℕ) :
    matMul (matPow M k) M = matMul M (matPow M k) := by
  induction k with
  | zero => rw [matPow, matOne_mul, mul_matOne]
  | succ k ih =>
    calc matMul (matMul M (matPow M k)) M
        = matMul M (matMul (matPow M k) M) := matMul_assoc _ _ _
      _ = matMul M (matMul M (matPow M k)) := by rw [ih]

private theorem matPow_smul {q : ℕ} (c : ℝ) (M : Mat q) (k : ℕ) :
    matPow (matSmul c M) k = matSmul (c ^ k) (matPow M k) := by
  induction k with
  | zero =>
    funext i j
    simp [matPow, matSmul]
  | succ k ih =>
    funext i j
    simp only [matPow, ih, matMul, matSmul, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum, smul_smul, pow_succ]

private theorem eulerMat_smul {q : ℕ} (c : ℝ) (M : Mat q) :
    eulerMat (matSmul c M) = matSmul c (eulerMat M) := by
  funext i j
  exact map_smul euler c (M i j)

private theorem matPow_zero_of_lt {q : ℕ} {M : Mat q} (hM : ∀ i j, cf (M i j) [] = 0) :
    ∀ {k : ℕ} (i j : Fin q) (w : List (Fin q)), w.length < k → cf (matPow M k i j) w = 0
  | 0, _, _, _, hw => by omega
  | k + 1, i, j, w, hw => by
    simp only [matPow, matMul, cf_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [cf_mul]
    refine Finset.sum_eq_zero fun s hs => ?_
    rcases s with _ | s
    · simp [hM i r]
    · have hs_lt := Finset.mem_range.mp hs
      have hdrop : (w.drop (s + 1)).length < k := by simp; omega
      rw [matPow_zero_of_lt hM r j (w.drop (s + 1)) hdrop, mul_zero]

private def invOneSub {q : ℕ} (M : Mat q) : Mat q :=
  fun i j => make fun w => ∑ k ∈ Finset.range (w.length + 1), cf (matPow M k i j) w

private theorem cf_invOneSub_eq {q : ℕ} {M : Mat q} (hM : ∀ i j, cf (M i j) [] = 0)
    (N : ℕ) (i j : Fin q) (w : List (Fin q)) (hN : w.length < N) :
    cf (invOneSub M i j) w = ∑ k ∈ Finset.range N, cf (matPow M k i j) w := by
  simp only [invOneSub, cf_make]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
  have hlt : w.length < k := by
    simp only [Finset.mem_range] at hk hnot
    omega
  exact matPow_zero_of_lt hM i j w hlt

private theorem invPair_oneSubMat {q : ℕ} {M : Mat q} (hM : ∀ i j, cf (M i j) [] = 0) :
    InvPair (matSub matOne M) (invOneSub M) where
  left := by
    funext i j
    ext w
    rw [matMul_sub, mul_matOne]
    simp only [matSub, cf_sub]
    set N : ℕ := w.length + 1
    have h1 : cf (invOneSub M i j) w =
        cf (matOne i j) w + ∑ k ∈ Finset.range N, cf (matPow M (k + 1) i j) w := by
      rw [cf_invOneSub_eq hM (N + 1) i j w (by omega), Finset.sum_range_succ']
      simp [matPow, add_comm]
    have h2 : cf (matMul (invOneSub M) M i j) w =
        ∑ k ∈ Finset.range N, cf (matPow M (k + 1) i j) w := by
      simp only [matMul, cf_sum, cf_mul]
      have hcut (r : Fin q) (s : ℕ) (_ : s ∈ Finset.range (w.length + 1)) :
          cf (invOneSub M i r) (w.take s) * cf (M r j) (w.drop s) =
            ∑ k ∈ Finset.range N, cf (matPow M k i r) (w.take s) * cf (M r j) (w.drop s) := by
        have hlt : (w.take s).length < N := by
          dsimp only [N]; simp only [List.length_take]; omega
        rw [cf_invOneSub_eq hM N i r (w.take s) hlt, Finset.sum_mul]
      have hsum_r (r : Fin q) :
          (∑ s ∈ Finset.range (w.length + 1),
              cf (invOneSub M i r) (w.take s) * cf (M r j) (w.drop s)) =
            ∑ k ∈ Finset.range N, cf (matPow M k i r * M r j) w := by
        rw [Finset.sum_congr rfl (hcut r), Finset.sum_comm]
        rfl
      simp_rw [hsum_r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← cf_sum]
      change cf (matMul (matPow M k) M i j) w = cf (matPow M (k + 1) i j) w
      rw [matPow_comm]
      rfl
    rw [h1, h2, add_sub_cancel_right]
  right := by
    funext i j
    ext w
    rw [sub_matMul, matOne_mul]
    simp only [matSub, cf_sub]
    set N : ℕ := w.length + 1
    have h1 : cf (invOneSub M i j) w =
        cf (matOne i j) w + ∑ k ∈ Finset.range N, cf (matPow M (k + 1) i j) w := by
      rw [cf_invOneSub_eq hM (N + 1) i j w (by omega), Finset.sum_range_succ']
      simp [matPow, add_comm]
    have h2 : cf (matMul M (invOneSub M) i j) w =
        ∑ k ∈ Finset.range N, cf (matPow M (k + 1) i j) w := by
      simp only [matMul, cf_sum, cf_mul]
      have hcut (r : Fin q) (s : ℕ) (_ : s ∈ Finset.range (w.length + 1)) :
          cf (M i r) (w.take s) * cf (invOneSub M r j) (w.drop s) =
            ∑ k ∈ Finset.range N, cf (M i r) (w.take s) * cf (matPow M k r j) (w.drop s) := by
        have hlt : (w.drop s).length < N := by
          dsimp only [N]; simp only [List.length_drop]; omega
        rw [cf_invOneSub_eq hM N r j (w.drop s) hlt, Finset.mul_sum]
      have hsum_r (r : Fin q) :
          (∑ s ∈ Finset.range (w.length + 1),
              cf (M i r) (w.take s) * cf (invOneSub M r j) (w.drop s)) =
            ∑ k ∈ Finset.range N, cf (M i r * matPow M k r j) w := by
        rw [Finset.sum_congr rfl (hcut r), Finset.sum_comm]
        rfl
      simp_rw [hsum_r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← cf_sum]
      rfl
    rw [h1, h2, add_sub_cancel_right]

private theorem cycTr_matElog_oneSubMat {q : ℕ} {M : Mat q}
    (hM : ∀ i j, cf (M i j) [] = 0) (w : List (Fin q)) :
    cycTr (matElog (matSub matOne M) (invOneSub M)) w =
      - ∑ k ∈ Finset.range (w.length + 1), cycTr (matMul (matPow M k) (eulerMat M)) w := by
  have heul : eulerMat (matSub matOne M) = matSmul (-1 : ℝ) (eulerMat M) := by
    funext i j
    simp only [eulerMat, matSub, matSmul, matOne, map_sub, neg_one_smul]
    split_ifs <;> simp
  have hpoint (i : Fin q) (v : List (Fin q)) (hv : v.length = w.length) :
      cf (matElog (matSub matOne M) (invOneSub M) i i) v =
        - ∑ k ∈ Finset.range (w.length + 1), cf (matMul (matPow M k) (eulerMat M) i i) v := by
    unfold matElog
    rw [heul]
    simp only [matMul, matSmul, neg_one_smul, mul_neg, Finset.sum_neg_distrib,
      cf_neg, cf_sum, cf_mul]
    congr 1
    have hsum_r (r : Fin q) :
        (∑ s ∈ Finset.range (v.length + 1),
            cf (invOneSub M i r) (v.take s) * cf (eulerMat M r i) (v.drop s)) =
          ∑ k ∈ Finset.range (w.length + 1),
            cf (matPow M k i r * eulerMat M r i) v := by
      have hcut (s : ℕ) (_ : s ∈ Finset.range (v.length + 1)) :
          cf (invOneSub M i r) (v.take s) * cf (eulerMat M r i) (v.drop s) =
            ∑ k ∈ Finset.range (w.length + 1),
              cf (matPow M k i r) (v.take s) * cf (eulerMat M r i) (v.drop s) := by
        have hlt : (v.take s).length < w.length + 1 := by
          simp only [List.length_take]; omega
        rw [cf_invOneSub_eq hM (w.length + 1) i r (v.take s) hlt, Finset.sum_mul]
      rw [Finset.sum_congr rfl hcut, Finset.sum_comm]
      rfl
    simp_rw [hsum_r]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cf_mul]
  unfold cycTr cyc
  have hinner (i : Fin q) :
      (∑ r ∈ Finset.range w.length,
          cf (matElog (matSub matOne M) (invOneSub M) i i) (rot r w)) =
        - ∑ k ∈ Finset.range (w.length + 1),
            ∑ r ∈ Finset.range w.length,
              cf (matMul (matPow M k) (eulerMat M) i i) (rot r w) := by
    have hcongr :
        (∑ r ∈ Finset.range w.length,
            cf (matElog (matSub matOne M) (invOneSub M) i i) (rot r w)) =
          ∑ r ∈ Finset.range w.length,
            (- ∑ k ∈ Finset.range (w.length + 1),
                cf (matMul (matPow M k) (eulerMat M) i i) (rot r w)) :=
      Finset.sum_congr rfl fun r _ => hpoint i (rot r w) (length_rot r w)
    rw [hcongr, Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]

end MatrixTrace

namespace Tuning

variable {q : ℕ} (p : Tuning q)

private def Y (C : Series (Fin q)) (i : Fin q) : Series (Fin q) :=
  (p.s * p.a) • (term (letter i) (p.shift C) * p.D C)

private def Ysum (C : Series (Fin q)) : Series (Fin q) :=
  ∑ i : Fin q, p.Y C i

private theorem Y_nil (C : Series (Fin q)) (i : Fin q) : cf (p.Y C i) [] = 0 := by
  simp [Y, term_nil (letter_nil i)]

private theorem scale_D_inv_mul_D {C : Series (Fin q)} (hc : p.Solves letter C) :
    (scale p.t (p.D C))⁻¹ * p.D C = 1 + p.Ysum C := by
  rw [hc.eqn, add_mul, inv_mul (p.D_nil hc.one), smul_mul_assoc, Finset.sum_mul,
    Finset.smul_sum]
  rfl

private theorem D_eq_scale_D_mul {C : Series (Fin q)} (hc : p.Solves letter C) :
    p.D C = scale p.t (p.D C) * (1 + p.Ysum C) := by
  rw [← p.scale_D_inv_mul_D hc, Series.mul_inv_cancel (by simp [p.D_nil hc.one])]

private theorem one_add_ainv_Y (C : Series (Fin q)) (i : Fin q) :
    1 + p.a⁻¹ • p.Y C i = (1 + letter i * p.shift C)⁻¹ * (1 + letter i * C) := by
  have ha : p.a⁻¹ * (p.s * p.a) = p.s := by
    have := p.an
    field_simp
  have hY : p.a⁻¹ • p.Y C i =
      (1 + letter i * p.shift C)⁻¹ * (letter i * (C - p.shift C)) := by
    unfold Y term
    rw [smul_smul, ha, ← mul_smul_comm, p.D_id C, mul_assoc]
  have h1 : cf (1 + letter i * p.shift C) [] = 1 := by simp
  calc 1 + p.a⁻¹ • p.Y C i
      = (1 + letter i * p.shift C)⁻¹ * (1 + letter i * p.shift C) +
          (1 + letter i * p.shift C)⁻¹ * (letter i * (C - p.shift C)) := by
            rw [inv_mul h1, hY]
    _ = (1 + letter i * p.shift C)⁻¹ *
          ((1 + letter i * p.shift C) + letter i * (C - p.shift C)) := by
            rw [← mul_add]
    _ = (1 + letter i * p.shift C)⁻¹ * (1 + letter i * C) := by
            congr 1; noncomm_ring

private theorem one_sub_sum_Kinv_tinv_Y {C : Series (Fin q)} (hc : p.Solves letter C) :
    1 - ∑ i : Fin q, (1 + p.a⁻¹ • p.Y C i)⁻¹ * (p.t⁻¹ • p.Y C i) =
      (scale p.t⁻¹ (p.D C))⁻¹ * p.D C := by
  have heq := congrArg (scale p.t⁻¹) hc.eqn
  have hD1 : cf (p.D C) [] = 1 := p.D_nil hc.one
  have hD2 : cf (scale p.t (p.D C)) [] = 1 := by simp [hD1]
  have hlhs : scale p.t⁻¹ (scale p.t (p.D C))⁻¹ = (p.D C)⁻¹ := by
    rw [scale_inv p.t⁻¹ hD2, scale_scale, inv_mul_cancel₀ p.tn, scale_one]
  have hterm (i : Fin q) :
      scale p.t⁻¹ (term (letter i) (p.shift C)) = p.t⁻¹ • term (letter i) C := by
    have h1 : cf (1 + letter i * p.shift C) [] = 1 := by simp
    have hsc : scale p.t⁻¹ (1 + letter i * p.shift C) = 1 + letter i * C := by
      simp only [shift, map_add, map_one, map_mul, scale_letter, scale_smul, scale_scale,
        inv_mul_cancel₀ p.tn, scale_one, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_comm p.t p.t⁻¹, one_smul]
    unfold term
    rw [map_mul, scale_inv p.t⁻¹ h1, hsc, scale_letter, mul_smul_comm]
  rw [hlhs, map_add, scale_inv p.t⁻¹ hD1, scale_smul, map_sum] at heq
  simp_rw [hterm] at heq
  have hmul := congrArg (· * p.D C) heq
  simp only [inv_mul hD1, add_mul, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum] at hmul
  have hsummand (i : Fin q) :
      (1 + p.a⁻¹ • p.Y C i)⁻¹ * (p.t⁻¹ • p.Y C i) =
        (p.s * p.a) • (p.t⁻¹ • (term (letter i) C * p.D C)) := by
    have h1 : cf (1 + letter i * p.shift C) [] = 1 := by simp
    have h2 : cf (1 + letter i * C) [] = 1 := by simp
    have hinv : (1 + p.a⁻¹ • p.Y C i)⁻¹ =
        (1 + letter i * C)⁻¹ * (1 + letter i * p.shift C) := by
      rw [p.one_add_ainv_Y C i, inv_prod (cf_inv_nil h1) h2]
      have hinv2 : ((1 + letter i * p.shift C)⁻¹)⁻¹ = 1 + letter i * p.shift C :=
        inv_eq (cf_inv_nil h1) (inv_mul h1)
      rw [hinv2]
    rw [hinv]
    unfold Y term
    rw [mul_smul_comm, mul_smul_comm, smul_comm p.t⁻¹]
    congr 2
    rw [mul_assoc (1 + letter i * C)⁻¹, ← mul_assoc (1 + letter i * p.shift C),
      ← mul_assoc (1 + letter i * p.shift C), mul_inv h1, one_mul, ← mul_assoc]
  simp_rw [hsummand]
  rw [hmul]; abel

private theorem scale_Y_rec {C : Series (Fin q)} (hc : p.Solves letter C) (i : Fin q) :
    scale p.t (p.Y C i) * (1 + p.Ysum C - (1 + p.t) • p.Y C i) = p.t • p.Y C i := by
  have h1 : cf (1 + letter i * p.shift C) [] = 1 := by simp
  have h2 : cf (1 + letter i * p.shift (p.shift C)) [] = 1 := by simp
  have hsc_id : 1 + p.a⁻¹ • scale p.t (p.Y C i) =
      (1 + letter i * p.shift (p.shift C))⁻¹ * (1 + letter i * p.shift C) := by
    have e := congrArg (scale p.t) (p.one_add_ainv_Y C i)
    have hlin1 : scale p.t (1 + letter i * C) = 1 + letter i * p.shift C := by
      simp [shift, scale_letter]
    have hlin2 : scale p.t (1 + letter i * p.shift C) =
        1 + letter i * p.shift (p.shift C) := by
      simp [shift, scale_letter]
    rw [map_add, map_one, scale_smul, map_mul, scale_inv p.t h1, hlin1, hlin2] at e
    exact e
  have hprod1 :
      (1 + p.a⁻¹ • scale p.t (p.Y C i)) *
        ((1 + letter i * p.shift C)⁻¹ * (1 + letter i * p.shift (p.shift C))) = 1 := by
    rw [hsc_id, mul_assoc, ← mul_assoc (1 + letter i * p.shift C), mul_inv h1,
      one_mul, inv_mul h2]
  have hfactor :
      ((1 + letter i * p.shift C)⁻¹ * (1 + letter i * p.shift (p.shift C))) *
        (1 + p.Ysum C) = 1 + p.Ysum C - (1 + p.t) • p.Y C i := by
    have hdiff : 1 + letter i * p.shift (p.shift C) =
        (1 + letter i * p.shift C) - (p.s * p.t) • (letter i * scale p.t (p.D C)) := by
      have hsd := p.shift_diff C
      have heq : p.shift (p.shift C) = p.shift C - (p.s * p.t) • scale p.t (p.D C) := by
        rw [← hsd]; abel
      rw [heq, mul_sub, mul_smul_comm, add_sub_assoc]
    have hat : p.s * p.t = (1 + p.t) * (p.s * p.a) := by
      have hpos := p.pos
      unfold a
      field_simp
    rw [hdiff, mul_sub, inv_mul h1, mul_smul_comm, sub_mul, one_mul, smul_mul_assoc,
      ← mul_assoc (1 + letter i * p.shift C)⁻¹, mul_assoc _ (scale p.t (p.D C)),
      ← p.D_eq_scale_D_mul hc, hat, ← smul_smul]
    rfl
  have hmul := congrArg (· * (1 + p.Ysum C)) hprod1
  rw [mul_assoc, hfactor, one_mul] at hmul
  rw [add_mul, one_mul, smul_mul_assoc] at hmul
  have hsub : p.a⁻¹ • (scale p.t (p.Y C i) * (1 + p.Ysum C - (1 + p.t) • p.Y C i)) =
      (1 + p.t) • p.Y C i := by
    have h3 : (1 + p.Ysum C - (1 + p.t) • p.Y C i) +
        p.a⁻¹ • (scale p.t (p.Y C i) * (1 + p.Ysum C - (1 + p.t) • p.Y C i)) =
        (1 + p.Ysum C - (1 + p.t) • p.Y C i) + (1 + p.t) • p.Y C i := by
      simpa using hmul
    exact add_left_cancel h3
  have hsmul := congrArg (p.a • ·) hsub
  have ha1 : p.a * p.a⁻¹ = 1 := mul_inv_cancel₀ p.an
  have ha2 : p.a * (1 + p.t) = p.t := by
    have := p.pos
    unfold a
    field_simp
  rw [smul_smul, ha1, one_smul, smul_smul, ha2] at hsmul
  exact hsmul

private theorem exists_gSeries (C : Series (Fin q)) (i : Fin q) :
    ∃ g : Series (Fin q), cf g [] = 1 ∧ (1 + p.Y C i) * g = scale p.t g := by
  have htri : Triangular (fun g => (1 + p.Y C i) * g - scale p.t g)
      (fun n => 1 - p.t ^ n) := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      simp [p.Y_nil C i, hf]
    · intro n hn
      exact (sub_pos.mpr (p.pow_lt hn)).ne'
    · intro f g _ _ w hag
      have hmul := hag.mul_diff (1 + p.Y C i) w le_rfl
      rw [mul_sub, cf_sub] at hmul
      simp only [cf_add, cf_one, ↓reduceIte, p.Y_nil C i, add_zero, one_mul] at hmul
      simp only [cf_sub, cf_scale]
      linear_combination hmul
  obtain ⟨g, hg1, hg2⟩ := htri.solve
  exact ⟨g, hg1, sub_eq_zero.mp hg2⟩

private def gSeries (C : Series (Fin q)) (i : Fin q) : Series (Fin q) :=
  (p.exists_gSeries C i).choose

private theorem gSeries_nil (C : Series (Fin q)) (i : Fin q) :
    cf (p.gSeries C i) [] = 1 :=
  (p.exists_gSeries C i).choose_spec.1

private theorem gSeries_eqn (C : Series (Fin q)) (i : Fin q) :
    (1 + p.Y C i) * p.gSeries C i = scale p.t (p.gSeries C i) :=
  (p.exists_gSeries C i).choose_spec.2

private def Bmat (C : Series (Fin q)) : Mat q :=
  fun i j =>
    if i = j then 0
    else (scale p.t (p.gSeries C i))⁻¹ * p.Y C i * p.gSeries C j

private theorem Bmat_nil (C : Series (Fin q)) (i j : Fin q) :
    cf (p.Bmat C i j) [] = 0 := by
  unfold Bmat
  split_ifs
  · simp
  · simp [p.Y_nil C i]

private theorem Bmat_rec {C : Series (Fin q)} (hc : p.Solves letter C)
    {i j : Fin q} (hij : i ≠ j) :
    p.t • p.Bmat C i j - scale p.t (p.Bmat C i j) =
      ∑ k : Fin q, scale p.t (p.Bmat C i k) * p.Bmat C k j := by
  set g := p.gSeries C
  set g' : Fin q → Series (Fin q) := fun r => scale p.t (g r)
  set g'' : Fin q → Series (Fin q) := fun r => scale p.t (g' r)
  set Y' : Fin q → Series (Fin q) := fun r => scale p.t (p.Y C r)
  have hg_nil (r : Fin q) : cf (g r) [] = 1 := p.gSeries_nil C r
  have hg'_nil (r : Fin q) : cf (g' r) [] = 1 := by simp [g', hg_nil r]
  have hg''_eq (r : Fin q) : g'' r = (1 + Y' r) * g' r := by
    calc g'' r = scale p.t ((1 + p.Y C r) * g r) := by
          dsimp only [g'', g', g]; rw [p.gSeries_eqn C r]
      _ = (1 + Y' r) * g' r := by simp [map_mul, g', Y']
  have hg''_inv_mul (r : Fin q) : (g'' r)⁻¹ * (1 + Y' r) = (g' r)⁻¹ := by
    have h1 : cf (1 + Y' r) [] = 1 := by simp [Y', p.Y_nil C r]
    rw [hg''_eq r, inv_prod h1 (hg'_nil r), mul_assoc, inv_mul h1, mul_one]
  have hterm (k : Fin q) :
      scale p.t (p.Bmat C i k) * p.Bmat C k j =
        if k = i ∨ k = j then 0 else (g'' i)⁻¹ * (Y' i * p.Y C k) * g j := by
    by_cases hki : k = i
    · subst hki; simp [Bmat]
    · by_cases hkj : k = j
      · subst hkj; simp [Bmat]
      · have hik : i ≠ k := fun h => hki h.symm
        simp only [hki, hkj, or_self, ↓reduceIte, Bmat, hik]
        rw [map_mul, map_mul, scale_inv p.t (hg'_nil i)]
        dsimp only [g', g'', Y', g]
        calc ((g'' i)⁻¹ * Y' i * g' k) * ((g' k)⁻¹ * p.Y C k * g j)
            = (g'' i)⁻¹ * Y' i * (g' k * (g' k)⁻¹) * p.Y C k * g j := by
                simp only [mul_assoc]
          _ = (g'' i)⁻¹ * (Y' i * p.Y C k) * g j := by
                rw [mul_inv (hg'_nil k), mul_one, mul_assoc (g'' i)⁻¹]
  simp_rw [hterm]
  have hsum_Y :
      (∑ k : Fin q, if k = i ∨ k = j then (0 : Series (Fin q))
        else (g'' i)⁻¹ * (Y' i * p.Y C k) * g j) =
      (g'' i)⁻¹ * (Y' i * (p.Ysum C - p.Y C i - p.Y C j)) * g j := by
    have hsplit : p.Ysum C = p.Y C i + p.Y C j +
        ∑ k : Fin q, if k = i ∨ k = j then 0 else p.Y C k := by
      unfold Ysum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        ← add_assoc]
      congr 1
      calc ∑ x ∈ (Finset.univ.erase i).erase j, p.Y C x
          = ∑ x : Fin q, if x ∈ (Finset.univ.erase i).erase j then p.Y C x else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext x; simp
        _ = ∑ k : Fin q, if k = i ∨ k = j then 0 else p.Y C k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]
    have hsub_Y : (∑ k : Fin q, if k = i ∨ k = j then 0 else p.Y C k) =
        p.Ysum C - p.Y C i - p.Y C j := by
      rw [hsplit]; abel
    rw [← hsub_Y, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hsum_Y]
  have halg : Y' i * (p.Ysum C - p.Y C i - p.Y C j) =
      p.t • ((1 + Y' i) * p.Y C i) - Y' i * (1 + p.Y C j) := by
    have hdecomp : p.Ysum C - p.Y C i - p.Y C j =
        (1 + p.Ysum C - (1 + p.t) • p.Y C i) + p.t • p.Y C i - (1 + p.Y C j) := by
      module
    rw [hdecomp, mul_sub, mul_add, p.scale_Y_rec hc i, mul_smul_comm, add_mul, one_mul,
      smul_add]
  rw [halg, mul_sub, sub_mul]
  have hleft1 : (g'' i)⁻¹ * (p.t • ((1 + Y' i) * p.Y C i)) * g j = p.t • p.Bmat C i j := by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc (g'' i)⁻¹, hg''_inv_mul i]
    simp [Bmat, hij, g', g]
  have hleft2 : (g'' i)⁻¹ * (Y' i * (1 + p.Y C j)) * g j = scale p.t (p.Bmat C i j) := by
    rw [mul_assoc (g'' i)⁻¹, mul_assoc (Y' i), p.gSeries_eqn C j]
    simp [Bmat, hij, map_mul, scale_inv p.t (hg'_nil i), g'', g', Y', g, mul_assoc]
  rw [hleft1, hleft2]

private theorem cf_mul_three_singleton {α : Type} {u v d : Series α}
    (hu : cf u [] = 1) (hv : cf v [] = 0) (hd : cf d [] = 1) (c : α) :
    cf (u * v * d) [c] = cf v [c] := by
  rw [cf_mul_cons, cf_mul_nil, hu, hv, mul_zero, zero_mul, zero_add,
    cf_mul, List.length_nil, Finset.sum_range_one, List.take_zero, List.drop_zero,
    cf_tail, hd, mul_one, cf_mul_cons, hu, one_mul,
    cf_mul, List.length_nil, Finset.sum_range_one, List.take_zero, List.drop_zero,
    hv, mul_zero, add_zero]

private theorem cf_Bmat_singleton {C : Series (Fin q)} (hc : p.Solves letter C)
    (i j c : Fin q) :
    cf (p.Bmat C i j) [c] = if i ≠ j ∧ c = i then p.s * p.a else 0 := by
  by_cases hij : i = j
  · subst hij; simp [Bmat]
  · have hg' : cf (scale p.t (p.gSeries C i))⁻¹ [] = 1 :=
      cf_inv_nil (by simp [p.gSeries_nil C i])
    have hterm1 : cf (1 + letter i * p.shift C)⁻¹ [] = 1 := cf_inv_nil (by simp)
    unfold Bmat
    simp only [hij, ↓reduceIte]
    rw [cf_mul_three_singleton hg' (p.Y_nil C i) (p.gSeries_nil C j) c]
    unfold Y term
    rw [cf_smul, mul_assoc (1 + letter i * p.shift C)⁻¹,
      ← mul_assoc _ (letter i) (p.D C),
      cf_mul_three_singleton hterm1 (letter_nil i) (p.D_nil hc.one) c, cf_letter]
    by_cases hci : c = i <;> simp [hij, hci]

private structure NonnegProper {q : ℕ} (M : Mat q) : Prop where
  nonneg (i j : Fin q) (v : List (Fin q)) : 0 ≤ cf (M i j) v
  proper {i j : Fin q} {v : List (Fin q)} : cf (M i j) v ≠ 0 → ProperPath i j v

private theorem NonnegProper.mul {q : ℕ} {M N : Mat q}
    (hM : NonnegProper M) (hN : NonnegProper N) :
    NonnegProper (matMul M N) where
  nonneg i j v := by
    simp only [matMul, cf_sum, cf_mul]
    exact Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (hM.nonneg i k (v.take r)) (hN.nonneg k j (v.drop r))
  proper {i j v} hne := by
    simp only [matMul, cf_sum, cf_mul] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have h1 : cf (M i k) (v.take r) ≠ 0 := left_ne_zero_of_mul hr
    have h2 : cf (N k j) (v.drop r) ≠ 0 := right_ne_zero_of_mul hr
    simpa [List.take_append_drop] using (hM.proper h1).append (hN.proper h2)

private theorem nonnegProper_Bmat {C : Series (Fin q)} (hc : p.Solves letter C) :
    NonnegProper (p.Bmat C) := by
  have hmain : ∀ n : ℕ, ∀ (i j : Fin q) (w : List (Fin q)), w.length = n →
      0 ≤ cf (p.Bmat C i j) w ∧ (cf (p.Bmat C i j) w ≠ 0 → ProperPath i j w) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i j w hlen
      rcases n with _ | _ | m
      · have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
        subst hw
        simp [p.Bmat_nil C i j]
      · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
        rw [p.cf_Bmat_singleton hc i j c]
        refine ⟨?_, ?_⟩
        · split_ifs
          · exact mul_nonneg p.spos.le p.apos.le
          · exact le_rfl
        · intro hne
          by_cases hcond : i ≠ j ∧ c = i
          · rcases hcond with ⟨hij, rfl⟩
            exact ⟨rfl, List.isChain_pair.mpr hij⟩
          · simp [hcond] at hne
      · by_cases hij : i = j
        · subst hij; simp [Bmat]
        · have hrec := congrArg (fun f => cf f w) (p.Bmat_rec hc hij)
          simp only [cf_sub, cf_smul, cf_scale, hlen, cf_sum, cf_mul] at hrec
          have hlhs : p.t * cf (p.Bmat C i j) w - p.t ^ (m + 2) * cf (p.Bmat C i j) w =
              (p.t - p.t ^ (m + 2)) * cf (p.Bmat C i j) w := by ring
          rw [hlhs] at hrec
          have hpos_coeff : 0 < p.t - p.t ^ (m + 2) := by
            have hlt : p.t ^ (m + 2) < p.t := by
              calc p.t ^ (m + 2)
                  = p.t ^ (m + 1) * p.t := pow_succ p.t (m + 1)
                _ < 1 * p.t := mul_lt_mul_of_pos_right (p.pow_lt (Nat.succ_pos m)) p.pos
                _ = p.t := one_mul p.t
            linarith
          have hterm_nonneg (k : Fin q) (r : ℕ) (hr : r ∈ Finset.range (m + 2 + 1)) :
              0 ≤ p.t ^ (w.take r).length * cf (p.Bmat C i k) (w.take r) *
                cf (p.Bmat C k j) (w.drop r) := by
            rcases eq_or_ne r 0 with rfl | hr0
            · simp [p.Bmat_nil C i k]
            · rcases eq_or_ne r (m + 2) with rfl | hrm
              · have hd : w.drop (m + 2) = [] := List.drop_eq_nil_of_le hlen.le
                simp [hd, p.Bmat_nil C k j]
              · have hlt_r : r < m + 2 := by
                  have := Finset.mem_range.mp hr
                  omega
                have hlen1 : (w.take r).length < m + 2 := by simp [hlen]; omega
                have hlen2 : (w.drop r).length < m + 2 := by simp [hlen]; omega
                have h1 := (ih _ hlen1 i k (w.take r) rfl).1
                have h2 := (ih _ hlen2 k j (w.drop r) rfl).1
                have h3 : 0 ≤ p.t ^ (w.take r).length := pow_nonneg p.pos.le _
                positivity
          have hrhs_nonneg : 0 ≤ (p.t - p.t ^ (m + 2)) * cf (p.Bmat C i j) w := by
            rw [hrec]
            exact Finset.sum_nonneg fun k _ =>
              Finset.sum_nonneg fun r hr => hterm_nonneg k r hr
          refine ⟨nonneg_of_mul_nonneg_right hrhs_nonneg hpos_coeff, fun hne => ?_⟩
          have hprod_ne : (p.t - p.t ^ (m + 2)) * cf (p.Bmat C i j) w ≠ 0 :=
            mul_ne_zero hpos_coeff.ne' hne
          rw [hrec] at hprod_ne
          obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_ne
          obtain ⟨r, hr, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
          have hr0 : r ≠ 0 := by
            rintro rfl
            simp [p.Bmat_nil C i k] at hterm_ne
          have hrm : r ≠ m + 2 := by
            rintro rfl
            have hd : w.drop (m + 2) = [] := List.drop_eq_nil_of_le hlen.le
            simp [hd, p.Bmat_nil C k j] at hterm_ne
          have hlen1 : (w.take r).length < m + 2 := by
            have := Finset.mem_range.mp hr
            simp [hlen]; omega
          have hlen2 : (w.drop r).length < m + 2 := by
            simp [hlen]; omega
          have hcf1 : cf (p.Bmat C i k) (w.take r) ≠ 0 :=
            right_ne_zero_of_mul (left_ne_zero_of_mul hterm_ne)
          have hcf2 : cf (p.Bmat C k j) (w.drop r) ≠ 0 :=
            right_ne_zero_of_mul hterm_ne
          have hp1 := (ih _ hlen1 i k (w.take r) rfl).2 hcf1
          have hp2 := (ih _ hlen2 k j (w.drop r) rfl).2 hcf2
          simpa [List.take_append_drop] using hp1.append hp2
  exact ⟨fun i j v => (hmain v.length i j v rfl).1,
         fun {i j v} h => (hmain v.length i j v rfl).2 h⟩

private theorem nonnegProper_eulerMat {q : ℕ} {M : Mat q} (hM : NonnegProper M) :
    NonnegProper (eulerMat M) where
  nonneg i j v := by
    rw [eulerMat, cf_euler]
    exact mul_nonneg (Nat.cast_nonneg v.length) (hM.nonneg i j v)
  proper {i j v} hne := by
    rw [eulerMat, cf_euler] at hne
    exact hM.proper (right_ne_zero_of_mul hne)

private theorem nonnegProper_matPow_eulerMat {C : Series (Fin q)} (hc : p.Solves letter C)
    (k : ℕ) : NonnegProper (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) := by
  induction k with
  | zero =>
    rw [matPow, matOne_mul]
    exact nonnegProper_eulerMat (p.nonnegProper_Bmat hc)
  | succ k ih =>
    rw [matPow, matMul_assoc]
    exact (p.nonnegProper_Bmat hc).mul ih

section Factorization

private theorem diagMat_mul {q : ℕ} (d : Fin q → Series (Fin q)) (A : Mat q) (i j : Fin q) :
    matMul (diagMat d) A i j = d i * A i j := by
  simp only [matMul, diagMat]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hik : i ≠ k := hki.symm
    simp [hik]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem mul_diagMat {q : ℕ} (A : Mat q) (d : Fin q → Series (Fin q)) (i j : Fin q) :
    matMul A (diagMat d) i j = A i j * d j := by
  simp only [matMul, diagMat]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem matElog_congr {q : ℕ} {A₁ A₁' A₂ A₂' : Mat q}
    (hEq : A₁ = A₂) (h1 : InvPair A₁ A₁') (h2 : InvPair A₂ A₂') :
    matElog A₁ A₁' = matElog A₂ A₂' := by
  subst hEq
  have huniq : A₁' = A₂' := by
    rw [← mul_matOne A₁', ← h2.right, ← matMul_assoc, h1.left, matOne_mul]
  rw [huniq]

private theorem conj_oneSub_smul_Bmat (C : Series (Fin q)) (c : ℝ) :
    matMul
      (matMul
        (matMul (diagMat fun i => 1 + p.Y C i) (diagMat (p.gSeries C)))
        (matSub matOne (matSmul c (p.Bmat C))))
      (diagMat fun i => (p.gSeries C i)⁻¹) =
    fun i j => (if i = j then 1 + (1 + c) • p.Y C i else 0) - c • p.Y C i := by
  funext i j
  rw [mul_diagMat, matMul_assoc, diagMat_mul, diagMat_mul]
  simp only [matSub, matOne, matSmul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Bmat, smul_zero, sub_zero, mul_one]
    rw [mul_assoc, mul_inv (p.gSeries_nil C i), mul_one]
    module
  · simp only [hij, ↓reduceIte, Bmat, zero_sub]
    have hg'_nil : cf (scale p.t (p.gSeries C i)) [] = 1 := by simp [p.gSeries_nil C i]
    rw [← mul_assoc (1 + p.Y C i), p.gSeries_eqn C i, mul_neg, neg_mul,
      mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc, Series.mul_inv_cancel hg'_nil,
      mul_inv (p.gSeries_nil C j), mul_one]

private theorem cycTr_conj_lhs (C : Series (Fin q)) (c : ℝ) (w : List (Fin q)) :
    let L := diagMat fun i => 1 + p.Y C i
    let L' := diagMat fun i => (1 + p.Y C i)⁻¹
    let G := diagMat (p.gSeries C)
    let G' := diagMat fun i => (p.gSeries C i)⁻¹
    let M := matSmul c (p.Bmat C)
    cycTr (matElog (matMul (matMul (matMul L G) (matSub matOne M)) G')
      (matMul G (matMul (invOneSub M) (matMul G' L')))) w =
      (∑ i : Fin q, cyc (elog (1 + p.Y C i)) w) -
        ∑ k ∈ Finset.range (w.length + 1),
          c ^ (k + 1) *
            cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w := by
  intro L L' G G' M
  have hL_nil : ∀ i, cf (1 + p.Y C i) [] = 1 := fun i => by simp [p.Y_nil C i]
  have hG_nil : ∀ i, cf (p.gSeries C i) [] = 1 := p.gSeries_nil C
  have hM_nil : ∀ i j, cf (M i j) [] = 0 := fun i j => by simp [M, matSmul, p.Bmat_nil C i j]
  have ipL : InvPair L L' := invPair_diagMat hL_nil
  have ipG : InvPair G G' := invPair_diagMat hG_nil
  have ipG' : InvPair G' G := ⟨ipG.right, ipG.left⟩
  have ipM : InvPair (matSub matOne M) (invOneSub M) := invPair_oneSubMat hM_nil
  have ipLG : InvPair (matMul L G) (matMul G' L') := ipL.mul ipG
  have ipLGM : InvPair (matMul (matMul L G) (matSub matOne M))
      (matMul (invOneSub M) (matMul G' L')) := ipLG.mul ipM
  rw [cycTr_matElog_mul ipLGM ipG', cycTr_matElog_mul ipLG ipM, cycTr_matElog_mul ipL ipG]
  have hG_inv_inv : G = diagMat (fun i => ((p.gSeries C i)⁻¹)⁻¹) := by
    funext i j
    simp only [G, diagMat]
    split_ifs with h
    · exact (inv_eq (cf_inv_nil (hG_nil i)) (inv_mul (hG_nil i))).symm
    · rfl
  have hG_cancel : cycTr (matElog G G') w + cycTr (matElog G' G) w = 0 := by
    have htr1 : cycTr (matElog G G') w = ∑ i : Fin q, cyc (elog (p.gSeries C i)) w :=
      cycTr_matElog_diagMat w
    have htr2 : cycTr (matElog G' G) w = ∑ i : Fin q, cyc (elog (p.gSeries C i)⁻¹) w := by
      conv_lhs => rw [hG_inv_inv]
      exact cycTr_matElog_diagMat w
    rw [htr1, htr2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [cyc_elog_inv (hG_nil i)]
    ring
  have hL_tr : cycTr (matElog L L') w = ∑ i : Fin q, cyc (elog (1 + p.Y C i)) w :=
    cycTr_matElog_diagMat w
  have hM_tr : cycTr (matElog (matSub matOne M) (invOneSub M)) w =
      - ∑ k ∈ Finset.range (w.length + 1),
          c ^ (k + 1) * cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w := by
    rw [cycTr_matElog_oneSubMat hM_nil w]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsmul : matMul (matPow M k) (eulerMat M) =
        matSmul (c ^ (k + 1)) (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) := by
      dsimp only [M]
      rw [matPow_smul, eulerMat_smul]
      funext i j
      simp only [matMul, matSmul, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum,
        smul_smul, pow_succ', mul_comm c (c ^ k)]
    rw [hsmul, cycTr_smul]
  linarith

private theorem cyc_cyclicSeries_eq {C : Series (Fin q)} (hc : p.Solves letter C)
    (w : List (Fin q)) :
    cyc (p.cyclicSeries C) w =
      ∑ k ∈ Finset.range (w.length + 1),
        (p.t⁻¹ ^ (k + 1) + (-1 : ℝ) ^ k) *
          cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w := by
  set L := diagMat fun i => 1 + p.Y C i
  set L' := diagMat fun i => (1 + p.Y C i)⁻¹
  set G := diagMat (p.gSeries C)
  set G' := diagMat fun i => (p.gSeries C i)⁻¹
  have hL_nil : ∀ i, cf (1 + p.Y C i) [] = 1 := fun i => by simp [p.Y_nil C i]
  have hG_nil : ∀ i, cf (p.gSeries C i) [] = 1 := p.gSeries_nil C
  have ipL : InvPair L L' := invPair_diagMat hL_nil
  have ipG : InvPair G G' := invPair_diagMat hG_nil
  have ipG' : InvPair G' G := ⟨ipG.right, ipG.left⟩
  have hD0 : cf (p.D C) [] = 1 := p.D_nil hc.one
  have hDt : cf (scale p.t (p.D C)) [] = 1 := by simp [hD0]
  have hDti : cf (scale p.t⁻¹ (p.D C)) [] = 1 := by simp [hD0]
  -- Equation A: c = -1
  set M₁ := matSmul (-1 : ℝ) (p.Bmat C)
  have hM₁_nil : ∀ i j, cf (M₁ i j) [] = 0 := fun i j => by simp [M₁, matSmul, p.Bmat_nil C i j]
  have ipLHS₁ : InvPair (matMul (matMul (matMul L G) (matSub matOne M₁)) G')
      (matMul G (matMul (invOneSub M₁) (matMul G' L'))) :=
    ((ipL.mul ipG).mul (invPair_oneSubMat hM₁_nil)).mul ipG'
  have hEqA_mat : matMul (matMul (matMul L G) (matSub matOne M₁)) G' = rankOneMat (p.Y C) := by
    rw [p.conj_oneSub_smul_Bmat C (-1 : ℝ)]
    funext i j
    simp only [rankOneMat, add_neg_cancel, zero_smul, add_zero, neg_one_smul, sub_neg_eq_add]
  have ipRHS₁ : InvPair (rankOneMat (p.Y C)) (rankOneInv (p.Y C)) :=
    invPair_rankOneMat (p.Y_nil C)
  have hEqA :
      (∑ i : Fin q, cyc (elog (1 + p.Y C i)) w) -
        (∑ k ∈ Finset.range (w.length + 1),
          (-1 : ℝ) ^ (k + 1) *
            cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w) =
      cyc (elog (p.D C)) w - cyc (elog (scale p.t (p.D C))) w := by
    rw [← p.cycTr_conj_lhs C (-1 : ℝ) w,
      matElog_congr hEqA_mat ipLHS₁ ipRHS₁,
      cycTr_matElog_rankOneMat (p.Y_nil C) w]
    change cyc (elog (1 + p.Ysum C)) w = _
    rw [← p.scale_D_inv_mul_D hc,
      cyc_elog_mul (cf_inv_nil hDt) hD0,
      cyc_elog_inv hDt]
    ring
  -- Equation B: c = p.t⁻¹
  set M₂ := matSmul p.t⁻¹ (p.Bmat C)
  have hM₂_nil : ∀ i j, cf (M₂ i j) [] = 0 := fun i j => by simp [M₂, matSmul, p.Bmat_nil C i j]
  have ipLHS₂ : InvPair (matMul (matMul (matMul L G) (matSub matOne M₂)) G')
      (matMul G (matMul (invOneSub M₂) (matMul G' L'))) :=
    ((ipL.mul ipG).mul (invPair_oneSubMat hM₂_nil)).mul ipG'
  set K := diagMat fun i => 1 + p.a⁻¹ • p.Y C i
  set K' := diagMat fun i => (1 + p.a⁻¹ • p.Y C i)⁻¹
  set u : Fin q → Series (Fin q) := fun i => - ((1 + p.a⁻¹ • p.Y C i)⁻¹ * (p.t⁻¹ • p.Y C i))
  have hK_nil : ∀ i, cf (1 + p.a⁻¹ • p.Y C i) [] = 1 := fun i => by simp [p.Y_nil C i]
  have hu_nil : ∀ i, cf (u i) [] = 0 := fun i => by simp [u, p.Y_nil C i]
  have ipRHS₂ : InvPair (matMul K (rankOneMat u)) (matMul (rankOneInv u) K') :=
    (invPair_diagMat hK_nil).mul (invPair_rankOneMat hu_nil)
  have hEqB_mat : matMul (matMul (matMul L G) (matSub matOne M₂)) G' =
      matMul K (rankOneMat u) := by
    rw [p.conj_oneSub_smul_Bmat C p.t⁻¹]
    have hainv : 1 + p.t⁻¹ = p.a⁻¹ := by
      have ht := p.tn
      unfold a
      field_simp [ht]
      ring
    funext i j
    rw [diagMat_mul]
    simp only [rankOneMat, u, mul_add, mul_neg, mul_inv_cancel (hK_nil i), hainv]
    split_ifs with hij
    · rw [mul_one]; abel
    · rw [mul_zero]; abel
  have hEqB :
      (∑ i : Fin q, cyc (elog (1 + p.Y C i)) w) -
        (∑ k ∈ Finset.range (w.length + 1),
          p.t⁻¹ ^ (k + 1) *
            cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w) =
      (∑ i : Fin q, (cyc (elog (1 + letter i * C)) w -
        cyc (elog (1 + letter i * p.shift C)) w)) +
      (cyc (elog (p.D C)) w - cyc (elog (scale p.t⁻¹ (p.D C))) w) := by
    rw [← p.cycTr_conj_lhs C p.t⁻¹ w,
      matElog_congr hEqB_mat ipLHS₂ ipRHS₂,
      cycTr_matElog_mul (invPair_diagMat hK_nil) (invPair_rankOneMat hu_nil) w,
      cycTr_matElog_diagMat w,
      cycTr_matElog_rankOneMat hu_nil w]
    have hK_sum :
        (∑ i : Fin q, cyc (elog (1 + p.a⁻¹ • p.Y C i)) w) =
          ∑ i : Fin q, (cyc (elog (1 + letter i * C)) w -
            cyc (elog (1 + letter i * p.shift C)) w) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : cf (1 + letter i * p.shift C) [] = 1 := by simp
      have h2 : cf (1 + letter i * C) [] = 1 := by simp
      rw [p.one_add_ainv_Y C i, cyc_elog_mul (cf_inv_nil h1) h2, cyc_elog_inv h1]
      ring
    have hu_sum :
        cyc (elog (1 + ∑ r : Fin q, u r)) w =
          cyc (elog (p.D C)) w - cyc (elog (scale p.t⁻¹ (p.D C))) w := by
      have hsum_eq : 1 + ∑ r : Fin q, u r = (scale p.t⁻¹ (p.D C))⁻¹ * p.D C := by
        simp only [u, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        exact p.one_sub_sum_Kinv_tinv_Y hc
      rw [hsum_eq, cyc_elog_mul (cf_inv_nil hDti) hD0, cyc_elog_inv hDti]
      ring
    rw [hK_sum, hu_sum]
  -- Combine Equation A - Equation B
  have hcyc_def : cyc (p.cyclicSeries C) w =
      cyc (elog (scale p.t⁻¹ (p.D C))) w - cyc (elog (scale p.t (p.D C))) w -
        ∑ i : Fin q, (cyc (elog (1 + letter i * C)) w -
          cyc (elog (1 + letter i * p.shift C)) w) := by
    unfold cyclicSeries
    simp only [cyc_sub, cyc_sum]
  have hcomb :
      (∑ k ∈ Finset.range (w.length + 1),
        (p.t⁻¹ ^ (k + 1) + (-1 : ℝ) ^ k) *
          cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w) =
      (∑ k ∈ Finset.range (w.length + 1),
        p.t⁻¹ ^ (k + 1) *
          cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w) -
      (∑ k ∈ Finset.range (w.length + 1),
        (-1 : ℝ) ^ (k + 1) *
          cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ (-1 : ℝ) k]
    ring
  rw [hcyc_def, hcomb]
  linarith

end Factorization

theorem cyc_cyclicSeries_nonneg {C : Series (Fin q)} (hc : p.Solves letter C)
    (w : List (Fin q)) :
    0 ≤ cyc (p.cyclicSeries C) w := by
  rw [p.cyc_cyclicSeries_eq hc w]
  refine Finset.sum_nonneg fun k _ => ?_
  have hw_pos : 0 < p.t⁻¹ ^ (k + 1) + (-1 : ℝ) ^ k := by
    have hinv : 1 < p.t⁻¹ := (one_lt_inv₀ p.pos).mpr p.lt
    have hpow : 1 < p.t⁻¹ ^ (k + 1) := one_lt_pow₀ hinv (Nat.succ_ne_zero k)
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]; linarith
    · rw [hk.neg_one_pow]; linarith
  have hnp := p.nonnegProper_matPow_eulerMat hc k
  have htr_nonneg : 0 ≤ cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) w :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun r _ => hnp.nonneg i i (rot r w)
  exact mul_nonneg hw_pos.le htr_nonneg

theorem cyc_cyclicSeries_proper {C : Series (Fin q)} (hc : p.Solves letter C)
    (c : Fin q) (u : List (Fin q)) :
    cyc (p.cyclicSeries C) (c :: c :: u) = 0 := by
  rw [p.cyc_cyclicSeries_eq hc (c :: c :: u)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hnp := p.nonnegProper_matPow_eulerMat hc k
  have htr : cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) (c :: c :: u) = 0 := by
    unfold cycTr cyc
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r hr => ?_
    by_contra hne
    exact not_properPath_rot_dup i c u (Finset.mem_range.mp hr) (hnp.proper hne)
  rw [htr, mul_zero]

private theorem exists_proper_cycle (hq : 3 ≤ q) :
    ∀ {n : ℕ}, 2 ≤ n → ∃ w : List (Fin q), w.length = n ∧ ProperPath ⟨0, by omega⟩ ⟨0, by omega⟩ w
  | 2, _ =>
    ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], rfl, rfl,
      List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
        (List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
          (List.isChain_singleton _))⟩
  | 3, _ =>
    ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], rfl, rfl,
      List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
        (List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
          (List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
            (List.isChain_singleton _)))⟩
  | n + 4, _ => by
    obtain ⟨w, hlen, hw⟩ := exists_proper_cycle hq (n := n + 2) (by omega)
    have h2 : ProperPath (⟨0, by omega⟩ : Fin q) ⟨0, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩] :=
      ⟨rfl,
        List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
          (List.IsChain.cons_cons (by intro h; cases Fin.ext_iff.mp h)
            (List.isChain_singleton _))⟩
    refine ⟨[⟨0, by omega⟩, ⟨1, by omega⟩] ++ w, by simp [hlen], h2.append hw⟩

private theorem cf_matPow_eulerMat_pos {C : Series (Fin q)} (hc : p.Solves letter C) :
    ∀ (u : List (Fin q)) (c j : Fin q),
      ProperPath c j (c :: u) →
      0 < cf (matMul (matPow (p.Bmat C) u.length) (eulerMat (p.Bmat C)) c j) (c :: u)
  | [], c, j, hpp => by
    have hcj : c ≠ j := List.isChain_pair.mp hpp.2
    rw [List.length_nil, matPow, matOne_mul]
    rw [show cf (eulerMat (p.Bmat C) c j) [c] = cf (p.Bmat C c j) [c] by
      simp [eulerMat]]
    rw [p.cf_Bmat_singleton hc c j c]
    simp only [hcj, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact mul_pos p.spos p.apos
  | d :: u', c, j, hpp => by
    have hcd : c ≠ d := (List.isChain_cons_cons.mp hpp.2).1
    have htail : ProperPath d j (d :: u') := ⟨rfl, (List.isChain_cons_cons.mp hpp.2).2⟩
    have ih := cf_matPow_eulerMat_pos hc u' d j htail
    rw [List.length_cons, matPow, matMul_assoc]
    set N := matMul (matPow (p.Bmat C) u'.length) (eulerMat (p.Bmat C))
    have hB := p.nonnegProper_Bmat hc
    have hN := p.nonnegProper_matPow_eulerMat hc u'.length
    have hprod_nn (k : Fin q) : 0 ≤ cf (p.Bmat C c k * N k j) (c :: d :: u') := by
      rw [cf_mul]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (hB.nonneg c k ((c :: d :: u').take r)) (hN.nonneg k j ((c :: d :: u').drop r))
    simp only [matMul, cf_sum]
    refine lt_of_lt_of_le (b := cf (p.Bmat C c d * N d j) (c :: d :: u')) ?_
      (Finset.single_le_sum (fun k _ => hprod_nn k) (Finset.mem_univ d))
    rw [cf_mul]
    have h1mem : 1 ∈ Finset.range ((c :: d :: u').length + 1) := by
      simp only [Finset.mem_range, List.length_cons]; omega
    have hcut_nn (r : ℕ) :
        0 ≤ cf (p.Bmat C c d) ((c :: d :: u').take r) * cf (N d j) ((c :: d :: u').drop r) :=
      mul_nonneg (hB.nonneg c d _) (hN.nonneg d j _)
    refine lt_of_lt_of_le
      (b := cf (p.Bmat C c d) ((c :: d :: u').take 1) * cf (N d j) ((c :: d :: u').drop 1)) ?_
      (Finset.single_le_sum (fun r _ => hcut_nn r) h1mem)
    change 0 < cf (p.Bmat C c d) [c] * cf (N d j) (d :: u')
    rw [p.cf_Bmat_singleton hc c d c]
    simp only [hcd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact mul_pos (mul_pos p.spos p.apos) ih

theorem sum_cyc_cyclicSeries_pos {C : Series (Fin q)} (hc : p.Solves letter C)
    (hq : 3 ≤ q) {n : ℕ} (hn : 2 ≤ n) :
    0 < ∑ f : Fin n → Fin q, cyc (p.cyclicSeries C) (List.ofFn f) := by
  obtain ⟨w, hlen, hpp⟩ := exists_proper_cycle hq hn
  let f₀ : Fin n → Fin q := fun r => w.get (r.cast hlen.symm)
  have hofFn : List.ofFn f₀ = w := by
    apply List.ext_getElem (by simp [hlen])
    intro m hm1 hm2
    simp [f₀]
  refine lt_of_lt_of_le (b := cyc (p.cyclicSeries C) (List.ofFn f₀)) ?_
    (Finset.single_le_sum (fun f _ => p.cyc_cyclicSeries_nonneg hc (List.ofFn f))
      (Finset.mem_univ f₀))
  rw [hofFn]
  rcases w with _ | ⟨c, u⟩
  · simp at hlen; omega
  have hc0 : (⟨0, by omega⟩ : Fin q) = c := by
    have : some c = some ⟨0, by omega⟩ := hpp.1
    exact (Option.some.inj this).symm
  have hpp' : ProperPath c c (c :: u) := hc0 ▸ hpp
  rw [p.cyc_cyclicSeries_eq hc (c :: u)]
  have hterm_nonneg (k : ℕ) :
      0 ≤ (p.t⁻¹ ^ (k + 1) + (-1 : ℝ) ^ k) *
        cycTr (matMul (matPow (p.Bmat C) k) (eulerMat (p.Bmat C))) (c :: u) := by
    have hw_pos : 0 < p.t⁻¹ ^ (k + 1) + (-1 : ℝ) ^ k := by
      have hinv : 1 < p.t⁻¹ := (one_lt_inv₀ p.pos).mpr p.lt
      have hpow : 1 < p.t⁻¹ ^ (k + 1) := one_lt_pow₀ hinv (Nat.succ_ne_zero k)
      rcases Nat.even_or_odd k with hk | hk
      · rw [hk.neg_one_pow]; linarith
      · rw [hk.neg_one_pow]; linarith
    have hnp := p.nonnegProper_matPow_eulerMat hc k
    exact mul_nonneg hw_pos.le (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun r _ => hnp.nonneg i i _)
  have humem : u.length ∈ Finset.range ((c :: u).length + 1) := by
    simp only [Finset.mem_range, List.length_cons]; omega
  refine lt_of_lt_of_le
    (b := (p.t⁻¹ ^ (u.length + 1) + (-1 : ℝ) ^ u.length) *
      cycTr (matMul (matPow (p.Bmat C) u.length) (eulerMat (p.Bmat C))) (c :: u)) ?_
    (Finset.single_le_sum (fun k _ => hterm_nonneg k) humem)
  have hw_pos : 0 < p.t⁻¹ ^ (u.length + 1) + (-1 : ℝ) ^ u.length := by
    have hinv : 1 < p.t⁻¹ := (one_lt_inv₀ p.pos).mpr p.lt
    have hpow : 1 < p.t⁻¹ ^ (u.length + 1) := one_lt_pow₀ hinv (Nat.succ_ne_zero _)
    rcases Nat.even_or_odd u.length with hk | hk
    · rw [hk.neg_one_pow]; linarith
    · rw [hk.neg_one_pow]; linarith
  refine mul_pos hw_pos ?_
  have hnp := p.nonnegProper_matPow_eulerMat hc u.length
  have hcyc_nn (i : Fin q) :
      0 ≤ cyc (matMul (matPow (p.Bmat C) u.length) (eulerMat (p.Bmat C)) i i) (c :: u) :=
    Finset.sum_nonneg fun r _ => hnp.nonneg i i (rot r (c :: u))
  unfold cycTr
  refine lt_of_lt_of_le
    (b := cyc (matMul (matPow (p.Bmat C) u.length) (eulerMat (p.Bmat C)) c c) (c :: u)) ?_
    (Finset.single_le_sum (fun i _ => hcyc_nn i) (Finset.mem_univ c))
  unfold cyc
  have h0mem : 0 ∈ Finset.range (c :: u).length := by
    simp only [Finset.mem_range, List.length_cons]; omega
  refine lt_of_lt_of_le
    (b := cf (matMul (matPow (p.Bmat C) u.length) (eulerMat (p.Bmat C)) c c)
      (rot 0 (c :: u))) ?_
    (Finset.single_le_sum
      (fun r _ => hnp.nonneg c c (rot r (c :: u))) h0mem)
  rw [rot_zero]
  exact p.cf_matPow_eulerMat_pos hc u c c hpp'

end Tuning
end TruthMines.Results.CycleColoring
