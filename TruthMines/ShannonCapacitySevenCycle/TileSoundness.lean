import TruthMines.ShannonCapacitySevenCycle.EvaluatorSoundness

/-!
# Soundness of `2D` Horner-Kronecker Polynomial Tile Verification and Tile Coverage

Proves the algebraic and combinatorial soundness of `checkProductTile` and `checkTileListCovers`:

1. Base-`Base` Horner polynomial evaluation (`evalBase`), coefficient extraction without carry
   (`evalBase_div_pow_mod`), `zipAddList` / `zipSubList` homomorphisms, and single-monomial bit
   clearing (`evalBase_set_zero_add_pow`).
2. Cauchy convolution (`polyMul`) and reverse-degree dot-product extraction (`revConvDot`),
   certifying that `((P * W) / X ^ 63) % X` computes the exact inner product of `64` indicator
   coefficients against `64` base-`B` lane polynomials whenever the `64`-coefficient sum is `< X`,
   and that `4`-row `Z = X ^ 128` batching (`dotBatch64`) extracts all four row dot products
   without inter-row carry.
3. Full soundness of `checkProductTile` (`checkProductTile_sound`) and `checkTileListCovers`
   (`checkTileListCovers_sound`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

/-! ## List Sum & Indexing Helpers -/

theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem list_sum_map_le {α : Type} (f g : α → ℕ) :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => le_refl 0
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (List.Mem.head _))
        (list_sum_map_le f g (fun y hy => h y (List.Mem.tail _ hy)))

theorem list_forall_eq_of_le_of_sum_eq {α : Type} (f g : α → ℕ) :
    ∀ {xs : List α},
      (∀ x ∈ xs, f x ≤ g x) →
      (xs.map f).sum = (xs.map g).sum →
      ∀ x ∈ xs, f x = g x
  | [], _, _, _, hx => nomatch hx
  | x :: xs, hle, hsum, y, hy => by
      simp only [List.map_cons, List.sum_cons] at hsum
      have hx_le : f x ≤ g x := hle x (List.Mem.head _)
      have hxs_le : (xs.map f).sum ≤ (xs.map g).sum :=
        list_sum_map_le f g (fun z hz => hle z (List.Mem.tail _ hz))
      rcases List.mem_cons.mp hy with rfl | htail
      · omega
      · exact list_forall_eq_of_le_of_sum_eq f g
          (fun z hz => hle z (List.Mem.tail _ hz)) (by omega) y htail

theorem list_getD_le_sum :
    ∀ (xs : List ℕ) (i : ℕ), xs.getD i 0 ≤ xs.sum
  | [], _ => le_refl 0
  | _ :: _, 0 => by simp [List.getD]
  | _ :: xs, i + 1 => by
      simp only [List.getD_cons_succ, List.sum_cons]
      exact le_trans (list_getD_le_sum xs i) (Nat.le_add_left _ _)

theorem list_mem_le_sum :
    ∀ {xs : List ℕ} {c : ℕ}, c ∈ xs → c ≤ xs.sum
  | [], _, h => nomatch h
  | _ :: xs, _, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_add_right _ xs.sum
      · exact le_trans (list_mem_le_sum htl) (Nat.le_add_left _ _)

theorem list_take_sum_le :
    ∀ (xs : List ℕ) (k : ℕ), (xs.take k).sum ≤ xs.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, k + 1 => by
      simp only [List.take_succ_cons, List.sum_cons]
      exact Nat.add_le_add_left (list_take_sum_le xs k) x

theorem list_take_sum_succ :
    ∀ (xs : List ℕ) (d : ℕ), (xs.take d).sum + xs.getD d 0 = (xs.take (d + 1)).sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, d + 1 => by
      simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
      rw [Nat.add_assoc, list_take_sum_succ xs d]

/-! ## Base-`Base` Horner Representation (`evalBase`) -/

/-- Little-endian base-`Base` evaluation `∑_{i} cs[i] * Base^i`. -/
def evalBase (Base : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + Base * evalBase Base cs

@[simp]
theorem evalBase_nil (Base : ℕ) : evalBase Base [] = 0 := rfl

@[simp]
theorem evalBase_cons (Base c : ℕ) (cs : List ℕ) :
    evalBase Base (c :: cs) = c + Base * evalBase Base cs := rfl

theorem evalBase_replicate_zero (Base : ℕ) :
    ∀ (n : ℕ), evalBase Base (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, evalBase_replicate_zero Base n]

theorem evalBase_append (Base : ℕ) :
    ∀ (xs ys : List ℕ),
      evalBase Base (xs ++ ys) = evalBase Base xs + Base ^ xs.length * evalBase Base ys
  | [], ys => by simp
  | x :: xs, ys => by
      simp only [List.cons_append, evalBase_cons, evalBase_append Base xs ys, List.length_cons,
        pow_succ']
      ring

theorem evalBase_lt_pow {Base : ℕ} (hB : 0 < Base) :
    ∀ {cs : List ℕ}, (∀ c ∈ cs, c < Base) → evalBase Base cs < Base ^ cs.length
  | [], _ => by simp
  | c :: cs, hcs => by
      simp only [evalBase_cons, List.length_cons, pow_succ']
      have hc : c < Base := hcs c (List.Mem.head _)
      have hrec : evalBase Base cs + 1 ≤ Base ^ cs.length :=
        evalBase_lt_pow hB (fun x hx => hcs x (List.Mem.tail _ hx))
      calc
        c + Base * evalBase Base cs < Base + Base * evalBase Base cs :=
          Nat.add_lt_add_right hc _
        _ = Base * (evalBase Base cs + 1) := by ring
        _ ≤ Base * Base ^ cs.length := Nat.mul_le_mul_left Base hrec

theorem evalBase_div_pow_mod {Base : ℕ} (hB : 0 < Base) :
    ∀ (cs : List ℕ) (idx : ℕ),
      (∀ c ∈ cs, c < Base) →
      (evalBase Base cs / Base ^ idx) % Base = cs.getD idx 0
  | [], _, _ => by simp
  | c :: _, 0, hcs => by
      simp only [evalBase_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hcs c (List.Mem.head _))
  | c :: cs, idx + 1, hcs => by
      simp only [evalBase_cons, List.getD_cons_succ]
      have hc : c < Base := hcs c (List.Mem.head _)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_zero_iff.mpr (Or.inr hc), Nat.zero_add]
      exact evalBase_div_pow_mod hB cs idx (fun x hx => hcs x (List.Mem.tail _ hx))

private theorem zipAddList_cons_eq (x y : ℕ) (rxs rys : List ℕ) :
    zipAddList (x :: rxs) (y :: rys) = (x + y) :: zipAddList rxs rys := by
  rw [zipAddList_cons_cons, forceNat_eq, seqList_eq, nat_add_eq]

theorem zipAddList_getD :
    ∀ (xs ys : List ℕ) (i : ℕ),
      (zipAddList xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0
  | [], ys, i => by simp [zipAddList]
  | x :: rxs, [], i => by simp [zipAddList]
  | x :: rxs, y :: rys, i => by
      rw [zipAddList_cons_eq]
      cases i with
      | zero => simp
      | succ i' => simpa using zipAddList_getD rxs rys i'

theorem zipAddList_length :
    ∀ (xs ys : List ℕ), (zipAddList xs ys).length = max xs.length ys.length
  | [], ys => by simp [zipAddList]
  | x :: rxs, [] => by simp [zipAddList]
  | x :: rxs, y :: rys => by
      rw [zipAddList_cons_eq, List.length_cons, zipAddList_length rxs rys]
      simp [Nat.succ_max_succ]

theorem evalBase_zipAddList (Base : ℕ) :
    ∀ (xs ys : List ℕ),
      evalBase Base (zipAddList xs ys) = evalBase Base xs + evalBase Base ys
  | [], ys => by simp [zipAddList]
  | x :: rxs, [] => by simp [zipAddList]
  | x :: rxs, y :: rys => by
      rw [zipAddList_cons_eq]
      simp only [evalBase_cons, evalBase_zipAddList Base rxs rys]
      ring

private theorem zipSubList_cons_eq (x y : ℕ) (rxs rys : List ℕ) :
    zipSubList (x :: rxs) (y :: rys) = (x - y) :: zipSubList rxs rys := by
  rw [zipSubList_cons_cons, forceNat_eq, seqList_eq, nat_sub_eq]

theorem zipSubList_getD :
    ∀ (xs ys : List ℕ) (i : ℕ),
      (zipSubList xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0
  | [], _, _ => by simp [zipSubList]
  | x :: rxs, [], i => by simp [zipSubList]
  | x :: rxs, y :: rys, i => by
      rw [zipSubList_cons_eq]
      cases i with
      | zero => simp
      | succ i' => simpa using zipSubList_getD rxs rys i'

theorem zipSubList_length :
    ∀ (xs ys : List ℕ), (zipSubList xs ys).length = xs.length
  | [], _ => by simp [zipSubList]
  | x :: rxs, [] => by simp [zipSubList]
  | x :: rxs, _ :: rys => by
      rw [zipSubList_cons_eq, List.length_cons, List.length_cons, zipSubList_length rxs rys]

theorem evalBase_map_range_add (Base : ℕ) (f g : ℕ → ℕ) :
    ∀ (n : ℕ),
      evalBase Base ((List.range n).map (fun i => f i + g i)) =
        evalBase Base ((List.range n).map f) + evalBase Base ((List.range n).map g)
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          evalBase_append, evalBase_append, evalBase_append]
      simp only [List.length_map, List.length_range, List.map_singleton, evalBase_cons,
        evalBase_nil, Nat.mul_zero, Nat.add_zero]
      rw [evalBase_map_range_add Base f g n]
      ring

theorem evalBase_map_range_sub (Base : ℕ) (f g : ℕ → ℕ) :
    ∀ (n : ℕ), (∀ i < n, g i ≤ f i) →
      evalBase Base ((List.range n).map f) =
        evalBase Base ((List.range n).map (fun i => f i - g i)) +
          evalBase Base ((List.range n).map g)
  | 0, _ => by simp
  | n + 1, hle => by
      rw [← evalBase_map_range_add Base (fun i => f i - g i) g (n + 1)]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact (Nat.sub_add_cancel (hle i (List.mem_range.mp hi))).symm

theorem evalBase_map_range_le (Base : ℕ) (f g : ℕ → ℕ) (n : ℕ) (hle : ∀ i < n, g i ≤ f i) :
    evalBase Base ((List.range n).map g) ≤ evalBase Base ((List.range n).map f) := by
  rw [evalBase_map_range_sub Base f g n hle]
  exact Nat.le_add_left _ _

theorem evalBase_map_range_delta (Base : ℕ) (k v : ℕ) :
    ∀ (n : ℕ),
      evalBase Base ((List.range n).map (fun i => if i = k then v else 0)) =
        if k < n then v * Base ^ k else 0
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, evalBase_append,
          evalBase_map_range_delta Base k v n]
      simp only [List.length_map, List.length_range, List.map_singleton, evalBase_cons,
        evalBase_nil, Nat.mul_zero, Nat.add_zero]
      by_cases hkn : k < n
      · have hne : n ≠ k := by omega
        have hkn1 : k < n + 1 := by omega
        simp [hkn, hne, hkn1]
      · by_cases heq : n = k
        · subst heq
          simp [Nat.mul_comm]
        · have hnot1 : ¬ k < n + 1 := by omega
          simp [hkn, heq, hnot1]

theorem evalBase_replicate_one_mul_sub (X : ℕ) (hX : 2 ≤ X) :
    ∀ (n : ℕ), evalBase X (List.replicate n 1) * (X - 1) = X ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [List.replicate_succ, evalBase_cons]
      have hrec := evalBase_replicate_one_mul_sub X hX n
      have h1 : 1 ≤ X ^ n := Nat.one_le_pow _ _ (by omega)
      calc
        (1 + X * evalBase X (List.replicate n 1)) * (X - 1)
            = (X - 1) + X * (evalBase X (List.replicate n 1) * (X - 1)) := by ring
        _ = (X - 1) + X * (X ^ n - 1) := by rw [hrec]
        _ = X * X ^ n - 1 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have hXn : X ≤ X * X ^ n := by simpa using Nat.mul_le_mul_left X h1
            omega
        _ = X ^ (n + 1) - 1 := by rw [pow_succ']

theorem evalBase_replicate_one_eq_div (X n : ℕ) (hX : 2 ≤ X) :
    (X ^ n - 1) / (X - 1) = evalBase X (List.replicate n 1) := by
  rw [← evalBase_replicate_one_mul_sub X hX n]
  exact Nat.mul_div_cancel _ (by omega)

theorem evalBase_set_zero_add_pow (X : ℕ) :
    ∀ (cs : List ℕ) (idx : ℕ),
      idx < cs.length → cs.getD idx 0 = 1 →
      evalBase X cs = evalBase X (cs.set idx 0) + X ^ idx
  | [], _, hlt, _ => nomatch hlt
  | c :: cs, 0, _, h1 => by
      simp only [List.getD_cons_zero] at h1
      subst h1
      simp only [List.set_cons_zero, evalBase_cons, pow_zero]
      omega
  | c :: cs, idx + 1, hlt, h1 => by
      simp only [List.length_cons] at hlt
      simp only [List.getD_cons_succ] at h1
      simp only [List.set_cons_succ, evalBase_cons, pow_succ']
      rw [evalBase_set_zero_add_pow X cs idx (Nat.lt_of_succ_lt_succ hlt) h1]
      ring

/-! ## Cauchy Polynomial Multiplication (`polyMul`) & `4`-Row `Z`-Batched Dot Product -/

def polyAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: rxs, y :: rys => (x + y) :: polyAdd rxs rys

def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: rxs, ys => polyAdd (ys.map (x * ·)) (0 :: polyMul rxs ys)

theorem evalBase_polyAdd (X : ℕ) :
    ∀ (xs ys : List ℕ), evalBase X (polyAdd xs ys) = evalBase X xs + evalBase X ys
  | [], ys => by simp [polyAdd]
  | x :: rxs, [] => by simp [polyAdd]
  | x :: rxs, y :: rys => by
      simp only [polyAdd, evalBase_cons, evalBase_polyAdd X rxs rys]
      ring

theorem evalBase_map_mul (X a : ℕ) :
    ∀ (ys : List ℕ), evalBase X (ys.map (a * ·)) = a * evalBase X ys
  | [] => by simp
  | y :: rys => by
      simp only [List.map_cons, evalBase_cons, evalBase_map_mul X a rys]
      ring

theorem evalBase_polyMul (X : ℕ) :
    ∀ (xs ys : List ℕ), evalBase X (polyMul xs ys) = evalBase X xs * evalBase X ys
  | [], _ => by simp [polyMul]
  | x :: rxs, ys => by
      simp only [polyMul, evalBase_polyAdd, evalBase_map_mul, evalBase_cons,
        evalBase_polyMul X rxs ys]
      ring

theorem polyAdd_getD :
    ∀ (xs ys : List ℕ) (d : ℕ), (polyAdd xs ys).getD d 0 = xs.getD d 0 + ys.getD d 0
  | [], ys, d => by simp [polyAdd]
  | x :: rxs, [], d => by simp [polyAdd]
  | x :: rxs, y :: rys, 0 => by simp [polyAdd]
  | x :: rxs, y :: rys, d + 1 => by simpa [polyAdd] using polyAdd_getD rxs rys d

theorem map_mul_getD (a : ℕ) :
    ∀ (ys : List ℕ) (d : ℕ), (ys.map (a * ·)).getD d 0 = a * ys.getD d 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: rys, d + 1 => map_mul_getD a rys d

theorem polyMul_getD_le_take_sum :
    ∀ (xs ys : List ℕ), (∀ x ∈ xs, x ≤ 1) →
      ∀ (d : ℕ), (polyMul xs ys).getD d 0 ≤ (ys.take (d + 1)).sum
  | [], _, _, _ => by simp [polyMul]
  | x :: rxs, ys, hxs, d => by
      have hx : x ≤ 1 := hxs x (List.Mem.head _)
      have hrxs : ∀ z ∈ rxs, z ≤ 1 := fun z hz => hxs z (List.Mem.tail _ hz)
      cases d with
      | zero =>
          rw [polyMul, polyAdd_getD, map_mul_getD, List.getD_cons_zero, Nat.add_zero]
          have h1 : x * ys.getD 0 0 ≤ ys.getD 0 0 := by
            simpa using Nat.mul_le_mul_right (ys.getD 0 0) hx
          have h2 : ys.getD 0 0 ≤ (ys.take 1).sum := by
            rw [← list_take_sum_succ ys 0]; simp
          exact le_trans h1 h2
      | succ d' =>
          rw [polyMul, polyAdd_getD, map_mul_getD, List.getD_cons_succ]
          have h1 : x * ys.getD (d' + 1) 0 ≤ ys.getD (d' + 1) 0 := by
            simpa using Nat.mul_le_mul_right (ys.getD (d' + 1) 0) hx
          have h2 := polyMul_getD_le_take_sum rxs ys hrxs d'
          calc
            x * ys.getD (d' + 1) 0 + (polyMul rxs ys).getD d' 0
                ≤ ys.getD (d' + 1) 0 + (ys.take (d' + 1)).sum := Nat.add_le_add h1 h2
            _ = (ys.take (d' + 2)).sum := by
                rw [Nat.add_comm, list_take_sum_succ ys (d' + 1)]

theorem polyMul_mem_lt {X : ℕ} {xs ys : List ℕ}
    (hxs : ∀ x ∈ xs, x ≤ 1) (hys : ys.sum < X) :
    ∀ c ∈ polyMul xs ys, c < X := by
  intro c hc
  rcases List.mem_iff_getElem.mp hc with ⟨d, hd, rfl⟩
  rw [← list_getD_eq_getElem (polyMul xs ys) 0 hd]
  exact lt_of_le_of_lt
    (le_trans (polyMul_getD_le_take_sum xs ys hxs d) (list_take_sum_le ys (d + 1)))
    hys

/-- Reverse-degree convolution inner product `∑_{i < cs.length} cs[i] * ys[cs.length - 1 - i]`,
which for `cs.length = 64` equals `∑_{r < 64} cs[63 - r] * ys[r]`. -/
def revConvDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | c :: cs, ys => c * ys.getD cs.length 0 + revConvDot cs ys

theorem polyMul_getD_pred_len :
    ∀ (cs ys : List ℕ), cs ≠ [] →
      (polyMul cs ys).getD (cs.length - 1) 0 = revConvDot cs ys
  | [], _, hne => False.elim (hne rfl)
  | [c], ys, _ => by
      change (polyAdd (ys.map (c * ·)) [0]).getD 0 0 = c * ys.getD 0 0 + 0
      rw [polyAdd_getD, map_mul_getD]
      rfl
  | c :: c' :: rcs, ys, _ => by
      have hne : c' :: rcs ≠ [] := List.cons_ne_nil c' rcs
      have hih := polyMul_getD_pred_len (c' :: rcs) ys hne
      simp only [List.length_cons, Nat.add_sub_cancel] at hih
      change (polyAdd (ys.map (c * ·)) (0 :: polyMul (c' :: rcs) ys)).getD (rcs.length + 1) 0 =
        c * ys.getD (rcs.length + 1) 0 + revConvDot (c' :: rcs) ys
      rw [polyAdd_getD, map_mul_getD, List.getD_cons_succ, hih]

theorem revConvDot_eq_sum_range (cs ys : List ℕ) :
    ∀ (k : ℕ), cs.length = k →
      revConvDot cs ys =
        evalBase 1 ((List.range k).map (fun r => cs.getD (k - 1 - r) 0 * ys.getD r 0)) := by
  induction cs with
  | nil =>
      intro k hk; subst hk; simp [revConvDot]
  | cons c rcs ih =>
      intro k hk
      subst hk
      simp only [List.length_cons, Nat.add_sub_cancel, revConvDot]
      rw [List.range_succ, List.map_append, evalBase_append]
      simp only [List.length_map, List.length_range, one_pow, one_mul, List.map_singleton,
        evalBase_cons, evalBase_nil, Nat.add_zero, Nat.sub_self, List.getD_cons_zero]
      rw [Nat.add_comm]
      congr 1
      rw [ih rcs.length rfl]
      congr 1
      apply List.map_congr_left
      intro r hr
      have hrlt : r < rcs.length := List.mem_range.mp hr
      have hsub : rcs.length - r = (rcs.length - 1 - r) + 1 := by omega
      rw [hsub, List.getD_cons_succ]

/-- **Core `64`-Element Kronecker Polynomial Inner-Product Theorem**:
If `X ≥ 2`, `cs` has length `64` with `∀ x ∈ cs, x ≤ 1`, and `ys` has length `64` with
`ys.sum < X`, then `evalBase X cs * evalBase X ys < X ^ 128` and the `X ^ 63` base-`X` digit of
`evalBase X cs * evalBase X ys` equals `∑_{r < 64} cs[63 - r] * ys[r]`. -/
theorem kronecker64_dot_spec {X : ℕ} (hX : 2 ≤ X) {cs ys : List ℕ}
    (hcsLen : cs.length = 64) (hysLen : ys.length = 64)
    (hcs01 : ∀ x ∈ cs, x ≤ 1) (hysSum : ys.sum < X) :
    let P := evalBase X cs
    let W := evalBase X ys
    P * W < X ^ 64 * X ^ 64 ∧
    ((P * W) / X ^ 63) % X =
      evalBase 1 ((List.range 64).map (fun r => cs.getD (63 - r) 0 * ys.getD r 0)) := by
  have hXpos : 0 < X := by omega
  have hPLT : evalBase X cs < X ^ 64 := by
    rw [← hcsLen]
    exact evalBase_lt_pow hXpos (fun x hx => lt_of_le_of_lt (hcs01 x hx) hX)
  have hWLT : evalBase X ys < X ^ 64 := by
    rw [← hysLen]
    exact evalBase_lt_pow hXpos (fun y hy => lt_of_le_of_lt (list_mem_le_sum hy) hysSum)
  refine ⟨Nat.mul_lt_mul_of_lt_of_lt hPLT hWLT, ?_⟩
  rw [← evalBase_polyMul X cs ys,
      evalBase_div_pow_mod hXpos (polyMul cs ys) 63 (polyMul_mem_lt hcs01 hysSum)]
  have hne : cs ≠ [] := by intro h; rw [h] at hcsLen; simp at hcsLen
  have h63 : 63 = cs.length - 1 := by omega
  rw [h63, polyMul_getD_pred_len cs ys hne, revConvDot_eq_sum_range cs ys 64 hcsLen]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [hcsLen]

/-! ## `4`-Row `Z`-Batched Multiplication (`packFourRowsZ`, `extractAddDots`, `dotBatch64`) -/

theorem packFourRowsZ_eq_evalBase (Z : ℕ) {rps : List ℕ} (hlen : rps.length ≤ 4) :
    packFourRowsZ Z rps = evalBase Z rps := by
  rcases rps with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, tl⟩⟩⟩⟩
  · rfl
  · simp [packFourRowsZ]
  · simp [packFourRowsZ]
  · simp [packFourRowsZ]
  · cases tl with
    | nil => simp [packFourRowsZ]
    | cons _ _ => simp only [List.length_cons] at hlen; omega

theorem extractAddDots_spec (Xprev X Z b : ℕ) (hZ : 0 < Z) :
    ∀ (acc rps : List ℕ),
      acc.length = rps.length →
      (∀ r ∈ rps, r * b < Z) →
      extractAddDots Xprev X Z acc (evalBase Z rps * b) =
        (List.range acc.length).map
          (fun m => acc.getD m 0 + (((rps.getD m 0 * b) / Xprev) % X))
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a0 :: ras, r0 :: rrps, hlen, hlt => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hr0 : r0 * b < Z := hlt r0 (List.Mem.head _)
      have hrrps : ∀ r ∈ rrps, r * b < Z := fun r hr => hlt r (List.Mem.tail _ hr)
      have hmul : evalBase Z (r0 :: rrps) * b = r0 * b + Z * (evalBase Z rrps * b) := by
        simp only [evalBase_cons]; ring
      rw [hmul]
      rw [extractAddDots_cons]
      simp only [forceNat_eq, seqList_eq, nat_mod_eq, nat_div_eq, nat_add_eq]
      have hmod : (r0 * b + Z * (evalBase Z rrps * b)) % Z = r0 * b := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      have hdiv : (r0 * b + Z * (evalBase Z rrps * b)) / Z = evalBase Z rrps * b := by
        rw [Nat.add_mul_div_left _ _ hZ, Nat.div_eq_zero_iff.mpr (Or.inr hr0), Nat.zero_add]
      rw [hmod, hdiv, extractAddDots_spec Xprev X Z b hZ ras rrps hlen hrrps]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
        List.map_map]
      rfl

theorem popPackRows_spec :
    ∀ (rows : List (List ℕ)),
      (popPackRows rows).1 = rows.map (fun r => r.getD 0 0) ∧
      (popPackRows rows).2 = rows.map List.tail
  | [] => ⟨rfl, rfl⟩
  | r :: rs => by
      rw [popPackRows_cons]
      rcases popPackRows_spec rs with ⟨h1, h2⟩
      cases r with
      | nil => simp [h1, h2]
      | cons x rxs => simp [h1, h2]

theorem dotBatch64_spec (Xprev X Z : ℕ) (hZ : 0 < Z) :
    ∀ (bs : List ℕ) (curRows : List (List ℕ)) (acc : List ℕ),
      curRows.length ≤ 4 →
      acc.length = curRows.length →
      (∀ i < bs.length, ∀ r ∈ curRows, r.getD i 0 * bs.getD i 0 < Z) →
      dotBatch64 Xprev X Z curRows bs acc =
        (List.range curRows.length).map (fun m =>
          acc.getD m 0 +
            evalBase 1 ((List.range bs.length).map (fun i =>
              (((curRows.getD m []).getD i 0 * bs.getD i 0) / Xprev) % X)))
  | [], curRows, acc, _, haccLen, _ => by
      rw [dotBatch64_nil]
      apply List.ext_getElem
      · simp [haccLen]
      · intro m hm1 hm2
        simp only [List.length_map, List.length_range] at hm2
        simp only [List.getElem_map, List.getElem_range, List.length_nil, List.range_zero,
          List.map_nil, evalBase_nil, Nat.add_zero]
        exact (list_getD_eq_getElem acc 0 hm1).symm
  | b :: rbs, curRows, acc, hlen4, haccLen, hlt => by
      rw [dotBatch64_cons]
      simp only [seqProd_eq, forceNat_eq, seqList_eq]
      rcases popPackRows_spec curRows with ⟨hRps, hRem⟩
      rw [hRps, hRem]
      have hrpsLen : (curRows.map (fun r => r.getD 0 0)).length ≤ 4 := by
        simpa using hlen4
      have hremLen : (curRows.map List.tail).length = curRows.length := List.length_map _
      rw [packFourRowsZ_eq_evalBase Z hrpsLen, nat_mul_eq]
      let rps := curRows.map (fun r => r.getD 0 0)
      let remRows := curRows.map List.tail
      have hrpsLt : ∀ x ∈ rps, x * b < Z := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        simpa using hlt 0 (Nat.zero_lt_succ _) r hr
      have hExt := extractAddDots_spec Xprev X Z b hZ acc rps (by simp [rps, haccLen]) hrpsLt
      change dotBatch64 Xprev X Z remRows rbs (extractAddDots Xprev X Z acc (evalBase Z rps * b)) = _
      rw [hExt]
      let acc' := (List.range acc.length).map
        (fun m => acc.getD m 0 + (((rps.getD m 0 * b) / Xprev) % X))
      have hacc'Len : acc'.length = remRows.length := by simp [acc', haccLen, remRows]
      have hremLt : ∀ i < rbs.length, ∀ r' ∈ remRows, r'.getD i 0 * rbs.getD i 0 < Z := by
        intro i hi r' hr'
        rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
        have htailGet : r.tail.getD i 0 = r.getD (i + 1) 0 := by
          cases r <;> simp
        rw [htailGet]
        simpa using hlt (i + 1) (Nat.succ_lt_succ hi) r hr
      rw [dotBatch64_spec Xprev X Z hZ rbs remRows acc' (by simpa [remRows] using hlen4) hacc'Len hremLt]
      rw [hremLen]
      apply List.map_congr_left
      intro m hm
      have hmLt : m < curRows.length := List.mem_range.mp hm
      have hmAccLt : m < acc.length := by omega
      have hAcc'Get : acc'.getD m 0 = acc.getD m 0 + (((rps.getD m 0 * b) / Xprev) % X) := by
        rw [list_getD_eq_getElem acc' 0 (by simp [acc', hmAccLt])]
        simp [acc']
      have hRpsGet : rps.getD m 0 = (curRows.getD m []).getD 0 0 := by
        rw [list_getD_eq_getElem rps 0 (by simp [rps, hmLt]),
            list_getD_eq_getElem curRows [] hmLt]
        simp [rps]
      rw [hAcc'Get, hRpsGet]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, evalBase_cons, one_mul,
        List.getD_cons_zero, List.map_map]
      rw [Nat.add_assoc]
      congr 2
      congr 1
      apply List.map_congr_left
      intro i _
      have hRemGet : (remRows.getD m []).getD i 0 = (curRows.getD m []).getD (i + 1) 0 := by
        rw [list_getD_eq_getElem remRows [] (by simp [remRows, hmLt]),
            list_getD_eq_getElem curRows [] hmLt]
        simp only [remRows, List.getElem_map]
        cases curRows[m] <;> simp
      dsimp only [Function.comp]
      rw [hRemGet, List.getD_cons_succ]

/-! ## `buildVRStep` Specification -/

private def BuildVRInv (vCnt vLo : ℕ) (rowsPacked : BST ℕ) : BuildVRState → Prop
  | .fail => True
  | .done pairs tot maxLen =>
      pairs.length = vCnt ∧
      pairs = (List.range vCnt).map (fun j => (j, unpackPairsFO (rowsPacked.getD 0 (vLo + j)))) ∧
      (∀ j < vCnt, isStrictPairs (unpackPairsFO (rowsPacked.getD 0 (vLo + j))) = true) ∧
      tot = ((List.range vCnt).map (fun j => (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length)).sum ∧
      (∀ j < vCnt, (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ≤ maxLen)
  | .cont j tot maxLen acc =>
      j ≤ vCnt ∧
      acc.reverse = (List.range j).map (fun k => (k, unpackPairsFO (rowsPacked.getD 0 (vLo + k)))) ∧
      (∀ k < j, isStrictPairs (unpackPairsFO (rowsPacked.getD 0 (vLo + k))) = true) ∧
      tot = ((List.range j).map (fun k => (unpackPairsFO (rowsPacked.getD 0 (vLo + k))).length)).sum ∧
      (∀ k < j, (unpackPairsFO (rowsPacked.getD 0 (vLo + k))).length ≤ maxLen)

private theorem buildVRStep_inv (vCnt vLo : ℕ) (rowsPacked : BST ℕ) (st : BuildVRState)
    (h : BuildVRInv vCnt vLo rowsPacked st) :
    BuildVRInv vCnt vLo rowsPacked (buildVRStep vCnt vLo rowsPacked st) := by
  cases st with
  | fail => exact trivial
  | done p t m => exact h
  | cont j tot maxLen acc =>
      rcases h with ⟨hjle, hacc, hstrict, htot, hmax⟩
      unfold buildVRStep
      simp only [bcond_eq_ite, seqList_eq, forceNat_eq, nat_ble_eq_true, nat_add_eq]
      by_cases hj : vCnt ≤ j
      · simp only [hj, ↓reduceIte]
        have hjEq : j = vCnt := by omega
        subst hjEq
        rw [revList_eq, List.append_nil, hacc]
        refine ⟨by simp, rfl, hstrict, htot, hmax⟩
      · simp only [hj, ↓reduceIte]
        have hjLt : j < vCnt := by omega
        set row := unpackPairsFO (rowsPacked.getD 0 (vLo + j))
        by_cases hrow : isStrictPairs row = true
        · simp only [hrow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lenList_eq, Nat.add_zero]
          by_cases hle : maxLen ≤ row.length
          · simp only [hle, ↓reduceIte]
            refine ⟨hjLt, ?_, ?_, ?_, ?_⟩
            · rw [List.reverse_cons, hacc, List.range_succ, List.map_append, List.map_singleton]
            · intro k hk
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk'
              · exact hrow
              · exact hstrict k hk'
            · rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ← htot]
            · intro k hk
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk'
              · exact le_refl _
              · exact le_trans (hmax k hk') hle
          · simp only [hle, ↓reduceIte]
            refine ⟨hjLt, ?_, ?_, ?_, ?_⟩
            · rw [List.reverse_cons, hacc, List.range_succ, List.map_append, List.map_singleton]
            · intro k hk
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk'
              · exact hrow
              · exact hstrict k hk'
            · rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ← htot]
            · intro k hk
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk'
              · change row.length ≤ maxLen; omega
              · exact hmax k hk'
        · have hrowFalse : isStrictPairs row = false := Bool.eq_false_iff.mpr hrow
          simp [hrowFalse]
          trivial

theorem buildVR_sound {tLoop : BLoop} {vCnt vLo : ℕ} {rowsPacked : BST ℕ}
    {vRowsPairs : List (ℕ × List (ℕ × ℕ))} {expectedVTerms maxVRowLen : ℕ}
    (h : BuildVRState.toOption (iterateBLoop (buildVRStep vCnt vLo rowsPacked) tLoop (.cont 0 0 0 [])) =
      some (vRowsPairs, expectedVTerms, maxVRowLen)) :
    vRowsPairs.length = vCnt ∧
    vRowsPairs = (List.range vCnt).map (fun j => (j, unpackPairsFO (rowsPacked.getD 0 (vLo + j)))) ∧
    (∀ j < vCnt, isStrictPairs (unpackPairsFO (rowsPacked.getD 0 (vLo + j))) = true) ∧
    expectedVTerms = ((List.range vCnt).map (fun j => (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length)).sum ∧
    (∀ j < vCnt, (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ≤ maxVRowLen) :=
  iterateBLoop_of_toOption BuildVRState.toOption (BuildVRInv vCnt vLo rowsPacked)
    tLoop (.cont 0 0 0 []) h
    (by refine ⟨Nat.zero_le _, rfl, (fun _ hk => nomatch hk), by simp, (fun _ hk => nomatch hk)⟩)
    (buildVRStep_inv vCnt vLo rowsPacked)
    (fun s hs hopt => by cases s <;> simp_all [BuildVRState.toOption, BuildVRInv])

/-! ## `evalKJ64Step` & `buildWPolyChunks64` Specification -/

theorem finishZeroPad_eq :
    ∀ (k : ℕ) (revAcc : List ℕ),
      finishZeroPad k revAcc = revAcc.reverse ++ List.replicate k 0
  | 0, revAcc => by rw [finishZeroPad_zero, revList_eq]; simp
  | k + 1, revAcc => by
      rw [finishZeroPad_succ, finishZeroPad_eq k (0 :: revAcc)]
      simp [List.replicate_succ]

def wCoeff (kjList : List (ℕ × ℕ)) (powBBST : BST ℕ) (c m : ℕ) : ℕ :=
  ((kjList.filter (fun p => decide (p.1 = 64 * c + m))).map (fun p => powBBST.getD 0 p.2)).sum

theorem evalBase_range64_wCoeff_nil (powBBST : BST ℕ) (X c : ℕ) :
    evalBase X ((List.range 64).map (wCoeff [] powBBST c)) = 0 := by
  have hzero : (List.range 64).map (wCoeff [] powBBST c) = List.replicate 64 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, wCoeff,
        List.filter_nil, List.map_nil, List.sum_nil]
  rw [hzero, evalBase_replicate_zero]

theorem evalBase_range64_wCoeff_cons (powBBST powX64BST : BST ℕ) (X c : ℕ)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (hc : p.1 / 64 = c) :
    evalBase X ((List.range 64).map (wCoeff (p :: rest) powBBST c)) =
      evalBase X ((List.range 64).map (wCoeff rest powBBST c)) +
        powBBST.getD 0 p.2 * powX64BST.getD 0 (p.1 % 64) := by
  have hm : p.1 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hsplit : (List.range 64).map (wCoeff (p :: rest) powBBST c) =
      (List.range 64).map (fun m =>
        wCoeff rest powBBST c m + (if m = p.1 % 64 then powBBST.getD 0 p.2 else 0)) := by
    apply List.map_congr_left
    intro m hmMem
    have hmLt : m < 64 := List.mem_range.mp hmMem
    simp only [wCoeff, List.filter_cons]
    by_cases heq : m = p.1 % 64
    · have hdec : decide (p.1 = 64 * c + p.1 % 64) = true := decide_eq_true (by omega)
      simp only [heq, ↓reduceIte, hdec, List.map_cons, List.sum_cons]
      rw [Nat.add_comm]
    · have hpNe : p.1 ≠ 64 * c + m := by omega
      simp only [heq, ↓reduceIte]
      simp [hpNe]
  rw [hsplit, evalBase_map_range_add, evalBase_map_range_delta X (p.1 % 64) (powBBST.getD 0 p.2)]
  simp [hm, hX (p.1 % 64) (by omega)]

theorem evalBase_range64_wCoeff_cons_ne (powBBST : BST ℕ) (c : ℕ)
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (hc : p.1 / 64 ≠ c) :
    (List.range 64).map (wCoeff (p :: rest) powBBST c) =
      (List.range 64).map (wCoeff rest powBBST c) := by
  apply List.map_congr_left
  intro m hmMem
  have hmLt : m < 64 := List.mem_range.mp hmMem
  have hpNe : p.1 ≠ 64 * c + m := by omega
  simp [wCoeff, hpNe]

private def EvalKJ64Inv (b1 nCols nChunks vCnt X cnt0 : ℕ)
    (avBST powBBST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ))) : EvalKJ64State → Prop
  | .fail => True
  | .done wChunks cnt =>
      ∃ kjList : List (ℕ × ℕ),
        kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
        (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧
          memPair (avBST.getD 65537 p.1) b1 (vRowsBST.getD [] p.2) = true) ∧
        wChunks.length = nChunks ∧
        (∀ c < nChunks, wChunks.getD c 0 = evalBase X ((List.range 64).map (wCoeff kjList powBBST c))) ∧
        cnt = cnt0 + kjList.length
  | .cont n minCode curC curW cntAcc revChunks =>
      (curC < nChunks ∨ (n ≠ 0 ∧ n % 16777216 ≠ 0 ∧ nChunks ≤ ((n % 16777216 - 1) / 256) / 64)) ∧
      (n ≠ 0 ∧ n % 16777216 ≠ 0 ∧ minCode ≤ n % 16777216 - 1 → curC ≤ ((n % 16777216 - 1) / 256) / 64) ∧
      revChunks.length = curC ∧
      ∃ kjList : List (ℕ × ℕ),
        kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
        (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧ 256 * p.1 + p.2 < minCode ∧ p.1 / 64 ≤ curC ∧
          memPair (avBST.getD 65537 p.1) b1 (vRowsBST.getD [] p.2) = true) ∧
        (∀ c < curC, revChunks.reverse.getD c 0 =
          evalBase X ((List.range 64).map (wCoeff kjList powBBST c))) ∧
        curW = evalBase X ((List.range 64).map (wCoeff kjList powBBST curC)) ∧
        (∀ c, curC < c → (kjList.filter (fun p => decide (p.1 / 64 = c))) = []) ∧
        cntAcc = cnt0 + kjList.length

private theorem evalKJ64Step_inv (b1 nCols nChunks vCnt X cnt0 : ℕ)
    (avBST powBBST powX64BST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ)))
    (hChunks : nChunks = (nCols + 63) / 64)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (st : EvalKJ64State)
    (h : EvalKJ64Inv b1 nCols nChunks vCnt X cnt0 avBST powBBST vRowsBST st) :
    EvalKJ64Inv b1 nCols nChunks vCnt X cnt0 avBST powBBST vRowsBST
      (evalKJ64Step b1 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST st) := by
  cases st with
  | fail => exact trivial
  | done wc c => exact h
  | cont n minCode curC curW cntAcc revChunks =>
      rcases h with ⟨hcurC, hcurCLe, hrevLen, kjList, hpair, hmem, hchunks, hcurW, hgt, hcnt⟩
      unfold evalKJ64Step
      simp only [bcond_eq_ite, nat_beq_eq_true, nat_mod_eq, nat_div_eq, nat_sub_eq, nat_add_eq,
        nat_ble_eq_true, nat_mul_eq]
      have finish_ok (hLt : curC < nChunks) :
          EvalKJ64Inv b1 nCols nChunks vCnt X cnt0 avBST powBBST vRowsBST
            (.done (finishZeroPad (nChunks - (curC + 1)) (curW :: revChunks)) cntAcc) := by
        refine ⟨kjList, hpair, ?_, ?_, ?_, hcnt⟩
        · intro p hp
          rcases hmem p hp with ⟨hk, hj, _, _, hmp⟩
          exact ⟨hk, hj, hmp⟩
        · rw [finishZeroPad_eq, List.length_append, List.length_reverse, List.length_cons,
            hrevLen, List.length_replicate]
          omega
        · intro c hc
          rw [finishZeroPad_eq, List.reverse_cons]
          have hrev' : revChunks.reverse.length = curC := by simp [hrevLen]
          by_cases hc1 : c < curC
          · rw [list_getD_eq_getElem _ 0 (by simp [hrev']; omega),
              List.getElem_append_left (by simp [hrev']; omega),
              List.getElem_append_left (by simp [hrev', hc1])]
            rw [← list_getD_eq_getElem revChunks.reverse 0 (by simp [hrev', hc1])]
            exact hchunks c hc1
          · by_cases hc2 : c = curC
            · subst hc2
              rw [list_getD_eq_getElem _ 0 (by simp [hrev'])]
              simp [hrev', hcurW]
            · have hcGt : curC < c := by omega
              rw [list_getD_eq_getElem _ 0 (by simp [hrev']; omega),
                List.getElem_append_right (by simp [hrev']; omega)]
              simp only [List.getElem_replicate]
              have hfiltEmpty : kjList.filter (fun p => decide (p.1 / 64 = c)) = [] := hgt c hcGt
              have hzero : (List.range 64).map (wCoeff kjList powBBST c) = List.replicate 64 0 := by
                apply List.ext_getElem
                · simp
                · intro m hm1 _
                  have hm : m < 64 := by simpa using hm1
                  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, wCoeff]
                  have hsub : kjList.filter (fun p => decide (p.1 = 64 * c + m)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro p hp
                    have hp' := List.filter_eq_nil_iff.mp hfiltEmpty p hp
                    simp only [decide_eq_true_eq] at hp' ⊢
                    omega
                  simp [hsub]
              rw [hzero, evalBase_replicate_zero]
      by_cases hn : n = 0
      · simp [hn]
        have hLt : curC < nChunks := by rcases hcurC with h1 | ⟨h0, _⟩ <;> [exact h1; exact absurd hn h0]
        exact finish_ok hLt
      · simp only [hn, ↓reduceIte]
        by_cases hrem : n % 16777216 = 0
        · simp [hrem]
          have hLt : curC < nChunks := by rcases hcurC with h1 | ⟨_, h0, _⟩ <;> [exact h1; exact absurd hrem h0]
          exact finish_ok hLt
        · simp only [hrem, ↓reduceIte]
          set code := n % 16777216 - 1
          by_cases hmin : minCode ≤ code
          · have hminT : Nat.ble minCode code = true := (nat_ble_eq_true minCode code).mpr hmin
            simp only [hminT, Bool.not_true]
            set k := code / 256
            set j := code % 256
            by_cases hchunk : curC + 1 ≤ k / 64
            · simp only [hchunk, ↓reduceIte]
              refine ⟨?_, ?_, by simp [hrevLen], kjList, hpair, ?_, ?_, ?_, ?_, hcnt⟩
              · by_cases hc1 : curC + 1 < nChunks
                · exact Or.inl hc1
                · exact Or.inr ⟨hn, hrem, by omega⟩
              · intro _; exact hchunk
              · intro p hp
                rcases hmem p hp with ⟨hk, hj, hm, hdiv, hmp⟩
                exact ⟨hk, hj, hm, by omega, hmp⟩
              · intro c hc
                rw [List.reverse_cons]
                by_cases hcc : c < curC
                · have hrev' : revChunks.reverse.length = curC := by simp [hrevLen]
                  rw [list_getD_eq_getElem _ 0 (by simp [hrev']; omega),
                    List.getElem_append_left (by simp [hrev']; omega)]
                  rw [← list_getD_eq_getElem revChunks.reverse 0 (by omega)]
                  exact hchunks c hcc
                · have hceq : c = curC := by omega
                  rw [hceq]
                  have hrev' : revChunks.reverse.length = curC := by simp [hrevLen]
                  rw [list_getD_eq_getElem _ 0 (by simp [hrev']),
                    List.getElem_append_right (by simp [hrev'])]
                  simp [hrev', hcurW]
              · have hfiltEmpty : kjList.filter (fun p => decide (p.1 / 64 = curC + 1)) = [] :=
                  hgt (curC + 1) (by omega)
                have hzero : (List.range 64).map (wCoeff kjList powBBST (curC + 1)) = List.replicate 64 0 := by
                  apply List.ext_getElem
                  · simp
                  · intro m hm1 _
                    have hm : m < 64 := by simpa using hm1
                    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, wCoeff]
                    have hsub : kjList.filter (fun p => decide (p.1 = 64 * (curC + 1) + m)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro p hp
                      have hp' := List.filter_eq_nil_iff.mp hfiltEmpty p hp
                      simp only [decide_eq_true_eq] at hp' ⊢
                      omega
                    simp [hsub]
                rw [hzero, evalBase_replicate_zero]
              · intro c hc
                exact hgt c (by omega)
            · simp only [hchunk, ↓reduceIte]
              by_cases hbound : k + 1 ≤ nCols ∧ j + 1 ≤ vCnt
              · have hboundT : Bool.and (Nat.ble (k + 1) nCols) (Nat.ble (j + 1) vCnt) = true := by
                  simp [hbound.1, hbound.2]
                simp only [hboundT, Bool.not_true]
                by_cases hmp : memPair (avBST.getD 65537 k) b1 (vRowsBST.getD [] j) = true
                · simp only [hmp, Bool.not_true]
                  rw [forceNat_eq, forceNat_eq]
                  have hkLt : k < nCols := by omega
                  have hjLt : j < vCnt := by omega
                  have hcurCLt : curC < nChunks := by
                    have : k / 64 < nChunks := by rw [hChunks]; omega
                    omega
                  have hkChunk : k / 64 = curC := by
                    have h1 : k / 64 < curC + 1 := by omega
                    have h2 : curC ≤ k / 64 := hcurCLe ⟨hn, hrem, hmin⟩
                    omega
                  refine ⟨Or.inl hcurCLt, ?_, hrevLen, kjList ++ [(k, j)], ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · rintro ⟨_, _, hmin'⟩
                    have hcode : code < (n / 16777216) % 16777216 - 1 := by omega
                    have hk' : k ≤ ((n / 16777216) % 16777216 - 1) / 256 := by omega
                    omega
                  · rw [List.pairwise_append]
                    refine ⟨hpair, List.pairwise_singleton _ _, ?_⟩
                    intro p hp q hq
                    simp only [List.mem_singleton] at hq
                    subst hq
                    have hpm := (hmem p hp).2.2.1
                    omega
                  · intro p hp
                    rcases List.mem_append.mp hp with hp1 | hp2
                    · rcases hmem p hp1 with ⟨hpk, hpj, hpm, hpdiv, hpmp⟩
                      exact ⟨hpk, hpj, by omega, hpdiv, hpmp⟩
                    · simp only [List.mem_singleton] at hp2
                      subst hp2
                      exact ⟨hkLt, hjLt, by omega, by omega, hmp⟩
                  · intro c hc
                    rw [hchunks c hc]
                    have hcons : (List.range 64).map (wCoeff (kjList ++ [(k, j)]) powBBST c) =
                        (List.range 64).map (wCoeff kjList powBBST c) := by
                      apply List.map_congr_left
                      intro m hmMem
                      have hmLt : m < 64 := List.mem_range.mp hmMem
                      have hpNe : k ≠ 64 * c + m := by omega
                      simp [wCoeff, List.filter_append, hpNe]
                    rw [hcons]
                  · rw [hcurW]
                    have hcons : (List.range 64).map (wCoeff (kjList ++ [(k, j)]) powBBST curC) =
                        (List.range 64).map (wCoeff ((k, j) :: kjList) powBBST curC) := by
                      apply List.map_congr_left
                      intro m _
                      simp only [wCoeff, List.filter_append, List.filter_cons, List.map_append,
                        List.sum_append]
                      split_ifs <;> simp [Nat.add_comm]
                    rw [hcons, evalBase_range64_wCoeff_cons powBBST powX64BST X curC hX (k, j) kjList hkChunk]
                  · intro c hc
                    rw [List.filter_append]
                    simp [hgt c hc, show k / 64 ≠ c by omega]
                  · simp [hcnt, Nat.add_assoc]
                · have hmpF : memPair (avBST.getD 65537 k) b1 (vRowsBST.getD [] j) = false :=
                    Bool.eq_false_iff.mpr hmp
                  simp [hmpF, EvalKJ64Inv]
              · have hboundF : Bool.and (Nat.ble (k + 1) nCols) (Nat.ble (j + 1) vCnt) = false := by
                  simp only [Bool.and_eq_false_iff, nat_ble_eq_false]
                  omega
                simp [hboundF, EvalKJ64Inv]
          · simp [show code < minCode by omega, EvalKJ64Inv]

theorem evalKJ64_sound {tLoop : BLoop} {b1 nCols nChunks vCnt X kjPacked cnt : ℕ}
    {avBST powBBST powX64BST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    {wChunks : List ℕ} {cnt' : ℕ}
    (hChunks : nChunks = (nCols + 63) / 64)
    (hnChunks : 0 < nChunks)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (h : EvalKJ64State.toOption
      (iterateBLoop (evalKJ64Step b1 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST)
        tLoop (.cont kjPacked 0 0 0 cnt [])) = some (wChunks, cnt')) :
    ∃ kjList : List (ℕ × ℕ),
      kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
      (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧
        memPair (avBST.getD 65537 p.1) b1 (vRowsBST.getD [] p.2) = true) ∧
      wChunks.length = nChunks ∧
      (∀ c < nChunks, wChunks.getD c 0 = evalBase X ((List.range 64).map (wCoeff kjList powBBST c))) ∧
      cnt' = cnt + kjList.length :=
  iterateBLoop_of_toOption EvalKJ64State.toOption
    (EvalKJ64Inv b1 nCols nChunks vCnt X cnt avBST powBBST vRowsBST)
    tLoop (.cont kjPacked 0 0 0 cnt []) h
    (by
      refine ⟨Or.inl hnChunks, fun _ => Nat.zero_le _, rfl, [], List.Pairwise.nil,
        (fun _ hp => nomatch hp), (fun _ hc => nomatch hc), ?_, (fun _ _ => rfl), rfl⟩
      exact (evalBase_range64_wCoeff_nil powBBST X 0).symm)
    (evalKJ64Step_inv b1 nCols nChunks vCnt X cnt avBST powBBST powX64BST vRowsBST hChunks hX)
    (fun s hs hopt => by cases s <;> simp_all [EvalKJ64State.toOption, EvalKJ64Inv])

def wCoeffAll (triples : List (ℕ × ℕ × ℕ)) (powBBST : BST ℕ) (c m : ℕ) : ℕ :=
  ((triples.filter (fun t => decide (t.2.1 = 64 * c + m))).map (fun t => powBBST.getD 0 t.2.2)).sum

theorem evalBase_range64_wCoeffAll_add (triples1 triples2 : List (ℕ × ℕ × ℕ))
    (powBBST : BST ℕ) (X c : ℕ) :
    evalBase X ((List.range 64).map (wCoeffAll (triples1 ++ triples2) powBBST c)) =
      evalBase X ((List.range 64).map (wCoeffAll triples1 powBBST c)) +
        evalBase X ((List.range 64).map (wCoeffAll triples2 powBBST c)) := by
  have hsplit : (List.range 64).map (wCoeffAll (triples1 ++ triples2) powBBST c) =
      (List.range 64).map (fun m => wCoeffAll triples1 powBBST c m + wCoeffAll triples2 powBBST c m) := by
    apply List.map_congr_left
    intro m _
    simp [wCoeffAll, List.filter_append, List.map_append, List.sum_append]
  rw [hsplit, evalBase_map_range_add]

theorem evalBase_range64_wCoeffAll_nil (powBBST : BST ℕ) (X c : ℕ) :
    evalBase X ((List.range 64).map (wCoeffAll [] powBBST c)) = 0 := by
  have hzero : (List.range 64).map (wCoeffAll [] powBBST c) = List.replicate 64 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_replicate]
      simp [wCoeffAll]
  rw [hzero, evalBase_replicate_zero]

private theorem wCoeff_eq_wCoeffAll_map (b1 : ℕ) (kjList : List (ℕ × ℕ)) (powBBST : BST ℕ) (c : ℕ) :
    wCoeff kjList powBBST c = wCoeffAll (kjList.map (fun p => (b1, p.1, p.2))) powBBST c := by
  funext m
  simp only [wCoeff, wCoeffAll, List.filter_map, Function.comp_def, List.map_map]

private theorem assocGetD_append_singleton {α : Type} (d v : α) (b1 x : ℕ) :
    ∀ (l : List (ℕ × α)), (∀ p ∈ l, p.1 ≠ b1) →
      assocGetD d (l ++ [(b1, v)]) x = if x = b1 then v else assocGetD d l x
  | [], _ => rfl
  | (k, val) :: tl, hl => by
      simp only [List.cons_append, assocGetD]
      by_cases hxk : x = k
      · subst hxk
        have hne : x ≠ b1 := hl (x, val) List.mem_cons_self
        simp [hne]
      · simp only [hxk, ↓reduceIte]
        exact assocGetD_append_singleton d v b1 x tl (fun p hp => hl p (List.mem_cons_of_mem _ hp))

theorem buildWPolyChunks64_sound_aux {tLoop : BLoop} {nCols nChunks vCnt X : ℕ}
    {avBST powBBST powX64BST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    (hChunks : nChunks = (nCols + 63) / 64)
    (hnChunks : 0 < nChunks)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (bvGroups : List (ℕ × ℕ)) (minB : ℕ) (wTot : List ℕ) (cnt : ℕ)
    (acc : List (ℕ × List ℕ))
    (wPolyBST : BST (List ℕ)) (wTot' : List ℕ) (cnt' : ℕ)
    (hlen : bvGroups.length + acc.length ≤ 16383)
    (hwLen : wTot.length = nChunks)
    (haccPair : acc.Pairwise (fun p q => q.1 < p.1))
    (haccLt : ∀ p ∈ acc, p.1 < minB)
    (hPrev : ∃ prevTriples : List (ℕ × ℕ × ℕ),
      prevTriples.Pairwise (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
      (∀ t ∈ prevTriples, t.1 < minB ∧ t.2.1 < nCols ∧ t.2.2 < vCnt ∧
        memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true) ∧
      cnt = prevTriples.length ∧
      (∀ c < nChunks, wTot.getD c 0 = evalBase X ((List.range 64).map (wCoeffAll prevTriples powBBST c))) ∧
      (∀ b1,
        (assocGetD [] acc.reverse b1 = [] ∧ prevTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
        ((assocGetD [] acc.reverse b1).length = nChunks ∧
          ∀ c < nChunks, (assocGetD [] acc.reverse b1).getD c 0 =
            evalBase X ((List.range 64).map (wCoeffAll (prevTriples.filter (fun t => decide (t.1 = b1))) powBBST c)))))
    (hEq : buildWPolyChunks64 tLoop nCols nChunks vCnt avBST powBBST powX64BST vRowsBST
      bvGroups minB wTot cnt acc = some (wPolyBST, wTot', cnt')) :
    ∃ allTriples : List (ℕ × ℕ × ℕ),
      allTriples.Pairwise (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
      (∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
        memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true) ∧
      cnt' = allTriples.length ∧
      wTot'.length = nChunks ∧
      (∀ c < nChunks, wTot'.getD c 0 = evalBase X ((List.range 64).map (wCoeffAll allTriples powBBST c))) ∧
      (∀ b1,
        (wPolyBST.getD [] b1 = [] ∧ allTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
        ((wPolyBST.getD [] b1).length = nChunks ∧
          ∀ c < nChunks, (wPolyBST.getD [] b1).getD c 0 =
            evalBase X ((List.range 64).map (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c)))) := by
  induction bvGroups generalizing minB wTot cnt acc wPolyBST wTot' cnt' with
  | nil =>
      rw [buildWPolyChunks64_nil] at hEq
      injection hEq with hEq1
      injection hEq1 with hbst hEq2
      injection hEq2 with hwTotEq hcntEq
      subst hwTotEq
      subst hcntEq
      rcases hPrev with ⟨prevTriples, hpPair, hpMem, hcnt, hwGet, haccGet⟩
      have hnodup : acc.reverse.Pairwise (fun a b => a.1 < b.1) := by
        rw [List.pairwise_reverse]
        exact haccPair
      have hlen' : acc.reverse.length ≤ 16383 := by simpa using hlen
      refine ⟨prevTriples, hpPair, fun t ht => (hpMem t ht).2, hcnt, hwLen, hwGet, ?_⟩
      intro b1
      have hget : wPolyBST.getD [] b1 = assocGetD [] acc.reverse b1 := by
        rw [← hbst, revList_eq, List.append_nil, BST.getD_ofSorted acc.reverse hnodup hlen' [] b1]
      rw [hget]
      exact haccGet b1
  | cons hd rest ih =>
      rcases hd with ⟨b1, kjPacked⟩
      rw [buildWPolyChunks64_cons] at hEq
      dsimp only at hEq
      by_cases hbad : ¬(minB ≤ b1) ∨ kjPacked = 0
      · have hbadT : Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0) = true := by
          simp; omega
        rw [hbadT] at hEq
        simp at hEq
      · push Not at hbad
        rcases hbad with ⟨hbMin, hkjNe⟩
        have hbadF : Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0) = false := by
          simp [hbMin, hkjNe]
        rw [hbadF] at hEq
        simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        cases hRun : EvalKJ64State.toOption
            (iterateBLoop (evalKJ64Step b1 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST)
              tLoop (.cont kjPacked 0 0 0 cnt [])) with
        | none =>
            rw [hRun] at hEq
            simp at hEq
        | some res =>
            rcases res with ⟨wChunks, cnt1⟩
            rw [hRun] at hEq
            dsimp only at hEq
            simp only [seqList_eq, nat_add_eq] at hEq
            rcases evalKJ64_sound hChunks hnChunks hX hRun with
              ⟨kjList, hkjPair, hkjMem, hwcLen, hwcGet, hcnt1⟩
            rcases hPrev with ⟨prevTriples, hpPair, hpMem, hcnt, hwGet, haccGet⟩
            let newTriples := kjList.map (fun p => (b1, p.1, p.2))
            let combined := prevTriples ++ newTriples
            have haddLen : (zipAddList wTot wChunks).length = nChunks := by
              rw [zipAddList_length, hwLen, hwcLen, Nat.max_self]
            have haccPair' : ((b1, wChunks) :: acc).Pairwise (fun p q => q.1 < p.1) := by
              refine List.Pairwise.cons (fun p hp => Nat.lt_of_lt_of_le (haccLt p hp) hbMin) haccPair
            have haccLt' : ∀ p ∈ (b1, wChunks) :: acc, p.1 < b1 + 1 := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact Nat.lt_succ_self b1
              · exact Nat.lt_trans (Nat.lt_of_lt_of_le (haccLt p hp) hbMin) (Nat.lt_succ_self b1)
            have hcombPair : combined.Pairwise
                (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) := by
              refine List.pairwise_append.mpr ⟨hpPair, ?_, ?_⟩
              · rw [List.pairwise_map]
                exact hkjPair.imp (fun {p q} hpq => Or.inr ⟨rfl, hpq⟩)
              · intro x hx y hy
                rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
                exact Or.inl (Nat.lt_of_lt_of_le (hpMem x hx).1 hbMin)
            have hcombMem : ∀ t ∈ combined, t.1 < b1 + 1 ∧ t.2.1 < nCols ∧ t.2.2 < vCnt ∧
                memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true := by
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · rcases hpMem t ht with ⟨h1, h2, h3, h4⟩
                exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le h1 hbMin) (Nat.lt_succ_self b1), h2, h3, h4⟩
              · rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
                rcases hkjMem p hp with ⟨h2, h3, h4⟩
                exact ⟨Nat.lt_succ_self b1, h2, h3, h4⟩
            have hcnt' : cnt1 = combined.length := by
              rw [hcnt1, hcnt, List.length_append, List.length_map]
            have hwGet' : ∀ c < nChunks, (zipAddList wTot wChunks).getD c 0 =
                evalBase X ((List.range 64).map (wCoeffAll combined powBBST c)) := by
              intro c hc
              dsimp only [combined, newTriples]
              rw [zipAddList_getD, hwGet c hc, hwcGet c hc, evalBase_range64_wCoeffAll_add,
                wCoeff_eq_wCoeffAll_map b1 kjList powBBST c]
            have haccGet' : ∀ x,
                (assocGetD [] ((b1, wChunks) :: acc).reverse x = [] ∧
                  combined.filter (fun t => decide (t.1 = x)) = []) ∨
                ((assocGetD [] ((b1, wChunks) :: acc).reverse x).length = nChunks ∧
                  ∀ c < nChunks, (assocGetD [] ((b1, wChunks) :: acc).reverse x).getD c 0 =
                    evalBase X ((List.range 64).map (wCoeffAll (combined.filter (fun t => decide (t.1 = x))) powBBST c))) := by
              intro x
              have hnotIn : ∀ p ∈ acc.reverse, p.1 ≠ b1 := by
                intro p hp hpeq
                have hp' := List.mem_reverse.mp hp
                exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (haccLt p hp') hbMin) hpeq
              have hrev : ((b1, wChunks) :: acc).reverse = acc.reverse ++ [(b1, wChunks)] := by
                simp
              rw [hrev, assocGetD_append_singleton [] wChunks b1 x acc.reverse hnotIn]
              by_cases hx : x = b1
              · subst hx
                simp only [↓reduceIte]
                have hpNil : prevTriples.filter (fun t => decide (t.1 = x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro t ht
                  simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpMem t ht).1 hbMin)]
                have hnAll : newTriples.filter (fun t => decide (t.1 = x)) = newTriples := by
                  rw [List.filter_eq_self]
                  intro t ht
                  rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
                  simp
                refine Or.inr ⟨hwcLen, fun c hc => ?_⟩
                dsimp only [combined]
                rw [hwcGet c hc, List.filter_append, hpNil, List.nil_append, hnAll]
                dsimp only [newTriples]
                rw [wCoeff_eq_wCoeffAll_map x kjList powBBST c]
              · simp only [hx, ↓reduceIte]
                have hnNil : newTriples.filter (fun t => decide (t.1 = x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro t ht
                  rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
                  simp [Ne.symm hx]
                dsimp only [combined]
                rw [List.filter_append, hnNil, List.append_nil]
                exact haccGet x
            exact ih (b1 + 1) (zipAddList wTot wChunks) cnt1 ((b1, wChunks) :: acc) wPolyBST wTot' cnt'
              (by simp only [List.length_cons] at hlen ⊢; omega)
              haddLen haccPair' haccLt'
              ⟨combined, hcombPair, hcombMem, hcnt', hwGet', haccGet'⟩ hEq

theorem buildWPolyChunks64_sound {tLoop : BLoop} {nCols nChunks vCnt X : ℕ}
    {avBST powBBST powX64BST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    {bvGroups : List (ℕ × ℕ)} {wPolyBST : BST (List ℕ)} {wTot : List ℕ} {cnt : ℕ}
    (hChunks : nChunks = (nCols + 63) / 64)
    (hnChunks : 0 < nChunks)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (hbvLen : bvGroups.length ≤ 16383)
    (hEq : buildWPolyChunks64 tLoop nCols nChunks vCnt avBST powBBST powX64BST vRowsBST
      bvGroups 0 (repVal nChunks 0) 0 [] = some (wPolyBST, wTot, cnt)) :
    ∃ allTriples : List (ℕ × ℕ × ℕ),
      allTriples.Pairwise (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
      (∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
        memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true) ∧
      cnt = allTriples.length ∧
      wTot.length = nChunks ∧
      (∀ c < nChunks, wTot.getD c 0 = evalBase X ((List.range 64).map (wCoeffAll allTriples powBBST c))) ∧
      (∀ b1,
        (wPolyBST.getD [] b1 = [] ∧ allTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
        ((wPolyBST.getD [] b1).length = nChunks ∧
          ∀ c < nChunks, (wPolyBST.getD [] b1).getD c 0 =
            evalBase X ((List.range 64).map (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c)))) :=
  buildWPolyChunks64_sound_aux hChunks hnChunks hX bvGroups 0 (repVal nChunks 0) 0 [] wPolyBST wTot cnt
    (by simpa using hbvLen)
    (by rw [repVal_eq_replicate, List.length_replicate]) List.Pairwise.nil (fun _ hp => nomatch hp)
    ⟨[], List.Pairwise.nil, (fun _ ht => nomatch ht), rfl,
      (fun c hc => by
        rw [repVal_eq_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun h => absurd hc h)]
        exact (evalBase_range64_wCoeffAll_nil powBBST X c).symm),
      (fun b1 => Or.inl ⟨rfl, rfl⟩)⟩
    hEq

/-! ## `subRStep` Specification -/

private theorem wCoeffAll_split (allTriples : List (ℕ × ℕ × ℕ)) (doneBs : List ℕ) (b1 : ℕ)
    (hb1NotIn : b1 ∉ doneBs) (powBBST : BST ℕ) (c m : ℕ) :
    wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs))) powBBST c m =
      wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs ++ [b1]))) powBBST c m +
        wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c m := by
  simp only [wCoeffAll, List.filter_filter, decide_not, List.mem_append, List.mem_singleton,
    Bool.decide_or, Bool.not_or]
  induction allTriples with
  | nil => simp
  | cons t ts ih =>
      by_cases ht1 : t.1 = b1
      · by_cases hm : t.2.1 = 64 * c + m
        · simp [ht1, hb1NotIn, hm]; omega
        · simp [ht1, hb1NotIn, hm]; exact ih
      · by_cases hnd : t.1 ∈ doneBs
        · simp [ht1, hnd]; exact ih
        · by_cases hm : t.2.1 = 64 * c + m
          · simp [ht1, hnd, hm]; omega
          · simp [ht1, hnd, hm]; exact ih

private def SubRInv (selfB nChunks X : ℕ) (powBBST : BST ℕ)
    (allTriples : List (ℕ × ℕ × ℕ)) (sepRPackedN : ℕ) : SubRState → Prop
  | .fail => True
  | .done preB =>
      selfB ∉ decodeU16 sepRPackedN ∧
      preB.length = nChunks ∧
      ∀ c < nChunks, preB.getD c 0 =
        evalBase X ((List.range 64).map
          (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ decodeU16 sepRPackedN))) powBBST c))
  | .cont n acc =>
      ∃ doneBs : List ℕ,
        doneBs ++ decodeU16 n = decodeU16 sepRPackedN ∧
        selfB ∉ doneBs ∧
        acc.length = nChunks ∧
        ∀ c < nChunks, acc.getD c 0 =
          evalBase X ((List.range 64).map
            (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs))) powBBST c))

private theorem subRStep_inv {selfB nChunks X : ℕ} {powBBST : BST ℕ} {wPolyBST : BST (List ℕ)}
    {allTriples : List (ℕ × ℕ × ℕ)} {sepRPackedN : ℕ}
    (hnChunks : 0 < nChunks)
    (hwPoly : ∀ b1,
      (wPolyBST.getD [] b1 = [] ∧ allTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
      ((wPolyBST.getD [] b1).length = nChunks ∧
        ∀ c < nChunks, (wPolyBST.getD [] b1).getD c 0 =
          evalBase X ((List.range 64).map (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c))))
    (hNodup : (decodeU16 sepRPackedN).Nodup)
    (s : SubRState) (hs : SubRInv selfB nChunks X powBBST allTriples sepRPackedN s) :
    SubRInv selfB nChunks X powBBST allTriples sepRPackedN (subRStep selfB wPolyBST s) := by
  cases s with
  | fail => exact trivial
  | done preB => exact hs
  | cont n acc =>
      rcases hs with ⟨doneBs, hEqDec, hSelfNot, hAccLen, hAccGet⟩
      unfold subRStep
      simp only [bcond_eq_ite, seqList_eq]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.beq_refl, ↓reduceIte, SubRInv]
        rw [decodeU16_zero, List.append_nil] at hEqDec
        rw [← hEqDec]
        exact ⟨hSelfNot, hAccLen, hAccGet⟩
      · have hn0b : Nat.beq n 0 = false := by simp [hn0]
        simp only [hn0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : n % 65536 = 0
        · have hr0b : Nat.beq (n % 65536) 0 = true := by simp [hr0]
          simp only [nat_mod_eq, hr0b, ↓reduceIte, SubRInv]
          rw [decodeU16_of_mod_zero n hr0, List.append_nil] at hEqDec
          rw [← hEqDec]
          exact ⟨hSelfNot, hAccLen, hAccGet⟩
        · have hr0b : Nat.beq (n % 65536) 0 = false := by simp [hr0]
          simp only [nat_mod_eq, hr0b, Bool.false_eq_true, ↓reduceIte, forceNat_eq, nat_sub_eq, nat_div_eq]
          let b1 := n % 65536 - 1
          by_cases hself : b1 = selfB
          · have hselfb : Nat.beq (n % 65536 - 1) selfB = true := by
              rw [nat_beq_eq_true]; exact hself
            simp only [hselfb, ↓reduceIte]
            exact trivial
          · have hselfb : Nat.beq (n % 65536 - 1) selfB = false := by
              rw [Bool.eq_false_iff]; simpa [nat_beq_eq_true] using hself
            simp only [hselfb, Bool.false_eq_true, ↓reduceIte]
            have hdec : decodeU16 n = b1 :: decodeU16 (n / 65536) := decodeU16_step hn0 hr0
            rw [hdec] at hEqDec
            have hb1NotIn : b1 ∉ doneBs := by
              rw [← hEqDec] at hNodup
              intro hb1
              exact (List.nodup_append'.mp hNodup).2.2 hb1 List.mem_cons_self
            have hDone' : (doneBs ++ [b1]) ++ decodeU16 (n / 65536) = decodeU16 sepRPackedN := by
              simpa [List.append_assoc] using hEqDec
            have hSelfNot' : selfB ∉ doneBs ++ [b1] := by
              simp [hSelfNot, Ne.symm hself]
            have hSplit : ∀ c < nChunks,
                evalBase X ((List.range 64).map
                  (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs))) powBBST c)) =
                evalBase X ((List.range 64).map
                  (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs ++ [b1]))) powBBST c)) +
                evalBase X ((List.range 64).map
                  (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c)) := by
              intro c _
              have hmap : (List.range 64).map
                  (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs))) powBBST c) =
                  (List.range 64).map (fun m =>
                    wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ doneBs ++ [b1]))) powBBST c m +
                    wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c m) := by
                apply List.map_congr_left
                intro m _
                exact wCoeffAll_split allTriples doneBs b1 hb1NotIn powBBST c m
              rw [hmap, evalBase_map_range_add]
            change SubRInv selfB nChunks X powBBST allTriples sepRPackedN
              (if (wPolyBST.getD [] b1).isEmpty then .cont (n / 65536) acc
               else .cont (n / 65536) (zipSubList acc (wPolyBST.getD [] b1)))
            by_cases hwp : (wPolyBST.getD [] b1).isEmpty
            · simp only [hwp, ↓reduceIte, SubRInv]
              have hnil : allTriples.filter (fun t => decide (t.1 = b1)) = [] := by
                rcases hwPoly b1 with ⟨_, hnil⟩ | ⟨hlen, _⟩
                · exact hnil
                · exfalso
                  have he : wPolyBST.getD [] b1 = [] := List.isEmpty_iff.mp hwp
                  rw [he, List.length_nil] at hlen
                  omega
              refine ⟨doneBs ++ [b1], hDone', hSelfNot', hAccLen, fun c hc => ?_⟩
              rw [hAccGet c hc, hSplit c hc, hnil, evalBase_range64_wCoeffAll_nil, Nat.add_zero]
            · simp only [hwp, Bool.false_eq_true, ↓reduceIte, SubRInv]
              rcases hwPoly b1 with ⟨hemp, _⟩ | ⟨_, hwpGet⟩
              · exfalso; simp [hemp] at hwp
              · refine ⟨doneBs ++ [b1], hDone', hSelfNot', ?_, fun c hc => ?_⟩
                · rw [zipSubList_length, hAccLen]
                · rw [zipSubList_getD, hAccGet c hc, hwpGet c hc, hSplit c hc, Nat.add_sub_cancel]

theorem subR_sound {tLoop : BLoop} {selfB nChunks X : ℕ} {powBBST : BST ℕ} {wPolyBST : BST (List ℕ)}
    {allTriples : List (ℕ × ℕ × ℕ)} {sepRPackedN : ℕ} {wTot preB : List ℕ}
    (hnChunks : 0 < nChunks)
    (hwLen : wTot.length = nChunks)
    (hwGet : ∀ c < nChunks, wTot.getD c 0 = evalBase X ((List.range 64).map (wCoeffAll allTriples powBBST c)))
    (hwPoly : ∀ b1,
      (wPolyBST.getD [] b1 = [] ∧ allTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
      ((wPolyBST.getD [] b1).length = nChunks ∧
        ∀ c < nChunks, (wPolyBST.getD [] b1).getD c 0 =
          evalBase X ((List.range 64).map (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c))))
    (hNodup : (decodeU16 sepRPackedN).Nodup)
    (hRun : SubRState.toOption
      (iterateBLoop (subRStep selfB wPolyBST) tLoop (.cont sepRPackedN wTot)) = some preB) :
    selfB ∉ decodeU16 sepRPackedN ∧
    preB.length = nChunks ∧
    ∀ c < nChunks, preB.getD c 0 =
      evalBase X ((List.range 64).map
        (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ decodeU16 sepRPackedN))) powBBST c)) :=
  iterateBLoop_of_toOption SubRState.toOption
    (SubRInv selfB nChunks X powBBST allTriples sepRPackedN)
    tLoop (.cont sepRPackedN wTot) hRun
    ⟨[], rfl, List.not_mem_nil, hwLen, fun c hc => by simpa using hwGet c hc⟩
    (subRStep_inv hnChunks hwPoly hNodup)
    (fun s hs hopt => by cases s <;> simp_all [SubRState.toOption, SubRInv])

/-! ## `subLMaskStep` & `buildPreL64` Specification -/

theorem finishBaseTail_eq :
    ∀ (remBase revAcc : List ℕ), finishBaseTail remBase revAcc = revAcc.reverse ++ remBase
  | [], revAcc => by rw [finishBaseTail_nil, revList_eq]
  | b :: rbs, revAcc => by
      rw [finishBaseTail_cons, finishBaseTail_eq rbs (b :: revAcc)]
      simp [List.append_assoc]

private theorem list_getD_set_zero :
    ∀ (cs : List ℕ) (idx j : ℕ),
      (cs.set idx 0).getD j 0 = if j = idx ∧ idx < cs.length then 0 else cs.getD j 0
  | [], _, _ => by simp
  | c :: tl, 0, 0 => by simp
  | c :: tl, 0, j + 1 => by simp
  | c :: tl, idx + 1, 0 => by simp
  | c :: tl, idx + 1, j + 1 => by
      simp only [List.set_cons_succ, List.getD_cons_succ, List.length_cons,
        list_getD_set_zero tl idx j, Nat.add_right_cancel_iff, Nat.succ_lt_succ_iff]

private theorem list_mem_set_le_one :
    ∀ (cs : List ℕ) (idx : ℕ), (∀ x ∈ cs, x ≤ 1) → ∀ x ∈ cs.set idx 0, x ≤ 1
  | [], _, _, _, hx => by simp at hx
  | c :: tl, 0, hle, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hxtl
      · omega
      · exact hle x (List.mem_cons_of_mem c hxtl)
  | c :: tl, idx + 1, hle, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hle x List.mem_cons_self
      · exact list_mem_set_le_one tl idx (fun y hy => hle y (List.mem_cons_of_mem c hy)) x hxtl

def SubLChunkValid (sepLByA : BST (BST ℕ)) (avBST : BST ℕ) (X selfA c val : ℕ) : Prop :=
  ∃ cs : List ℕ,
    cs.length = 64 ∧
    (∀ x ∈ cs, x ≤ 1) ∧
    val = evalBase X cs ∧
    ∀ m < 64, cs.getD (63 - m) 0 = 0 →
      sepBit sepLByA selfA (avBST.getD 65537 (64 * c + m)) = true

theorem subLChunkValid_allOnes64 (sepLByA : BST (BST ℕ)) (avBST : BST ℕ) (X selfA c : ℕ) :
    SubLChunkValid sepLByA avBST X selfA c (evalBase X (List.replicate 64 1)) := by
  refine ⟨List.replicate 64 1, List.length_replicate, ?_, rfl, ?_⟩
  · intro x hx
    rw [List.eq_of_mem_replicate hx]
  · intro m hm h0
    have hlt : 63 - m < 64 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h => absurd hlt h)] at h0
    simp at h0

def SubLRowValid (sepLByA : BST (BST ℕ)) (avBST : BST ℕ) (X nChunks selfA : ℕ)
    (chunks : List ℕ) : Prop :=
  chunks.length = nChunks ∧
  ∀ c < nChunks, SubLChunkValid sepLByA avBST X selfA c (chunks.getD c 0)

private def SubLMaskInv (sepLByA : BST (BST ℕ)) (avBST : BST ℕ)
    (X nChunks allOnes64 selfA : ℕ) : SubLMaskState → Prop
  | .fail => True
  | .done chunks => SubLRowValid sepLByA avBST X nChunks selfA chunks
  | .cont ksN minK curBand bandMask curC curP remBase revChunks =>
      curC + 1 + remBase.length = nChunks ∧
      revChunks.length = curC ∧
      remBase = List.replicate remBase.length allOnes64 ∧
      (curBand = 65536 ∨ bandMask = (sepLByA.getD .empty selfA).getD 0 curBand) ∧
      (64 * curC ≤ minK ∨ (ksN ≠ 0 ∧ ksN % 65536 ≠ 0 ∧ curC ≤ (ksN % 65536 - 1) / 64)) ∧
      (∀ c < curC, SubLChunkValid sepLByA avBST X selfA c (revChunks.reverse.getD c 0)) ∧
      ∃ curCs : List ℕ,
        curCs.length = 64 ∧
        (∀ x ∈ curCs, x ≤ 1) ∧
        curP = evalBase X curCs ∧
        (∀ m < 64, minK ≤ 64 * curC + m → curCs.getD (63 - m) 0 = 1) ∧
        (∀ m < 64, curCs.getD (63 - m) 0 = 0 →
          sepBit sepLByA selfA (avBST.getD 65537 (64 * curC + m)) = true)

private theorem list_getD_append_left {α : Type} (xs ys : List α) (d : α) {i : ℕ}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type} (xs ys : List α) (d : α) {i : ℕ}
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem subLMask_finish_valid {sepLByA : BST (BST ℕ)} {avBST : BST ℕ}
    {X nChunks allOnes64 selfA curC curP : ℕ} {remBase revChunks : List ℕ}
    (hOnes : allOnes64 = evalBase X (List.replicate 64 1))
    (hSumLen : curC + 1 + remBase.length = nChunks)
    (hRevLen : revChunks.length = curC)
    (hRemEq : remBase = List.replicate remBase.length allOnes64)
    (hPrev : ∀ c < curC, SubLChunkValid sepLByA avBST X selfA c (revChunks.reverse.getD c 0))
    (hCur : SubLChunkValid sepLByA avBST X selfA curC curP) :
    SubLRowValid sepLByA avBST X nChunks selfA (finishBaseTail remBase (curP :: revChunks)) := by
  rw [finishBaseTail_eq]
  have hApp : (curP :: revChunks).reverse ++ remBase = (revChunks.reverse ++ [curP]) ++ remBase := by
    simp
  rw [hApp]
  refine ⟨by simp [hRevLen]; omega, fun c hc => ?_⟩
  by_cases hc1 : c < curC
  · have hcL1 : c < revChunks.reverse.length := by simpa [hRevLen] using hc1
    have hcL2 : c < (revChunks.reverse ++ [curP]).length := by simp [hRevLen]; omega
    rw [list_getD_append_left _ _ _ hcL2, list_getD_append_left _ _ _ hcL1]
    exact hPrev c hc1
  · by_cases hc2 : c = curC
    · subst hc2
      have hL1 : revChunks.reverse.length ≤ c := by simp [hRevLen]
      have hL2 : c < (revChunks.reverse ++ [curP]).length := by simp [hRevLen]
      rw [list_getD_append_left _ _ _ hL2, list_getD_append_right _ _ _ hL1]
      simpa [hRevLen] using hCur
    · have hL2 : (revChunks.reverse ++ [curP]).length ≤ c := by simp [hRevLen]; omega
      rw [list_getD_append_right _ _ _ hL2]
      have hIdxLt : c - (revChunks.reverse ++ [curP]).length < remBase.length := by
        simp [hRevLen]; omega
      conv => arg 6; rw [hRemEq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
        ite_eq_left_iff.mpr (fun h => absurd hIdxLt h), Option.getD_some, hOnes]
      exact subLChunkValid_allOnes64 sepLByA avBST X selfA c

private theorem subLMaskStep_inv {sepLByA : BST (BST ℕ)} {avBST pow2_256BST powX64BST aBands : BST ℕ}
    {X nCols nChunks allOnes64 selfA : ℕ}
    (hOnes : allOnes64 = evalBase X (List.replicate 64 1))
    (haBands : aBands = sepLByA.getD .empty selfA)
    (havLt : ∀ k < nCols, avBST.getD 65537 k < 65536)
    (hp2 : ∀ off < 256, pow2_256BST.getD 1 off = 2 ^ off)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (s : SubLMaskState) (hs : SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA s) :
    SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
      (subLMaskStep selfA nCols avBST pow2_256BST powX64BST aBands s) := by
  cases s with
  | fail => exact trivial
  | done chunks => exact hs
  | cont ksN minK curBand bandMask curC curP remBase revChunks =>
      rcases hs with ⟨hSumLen, hRevLen, hRemEq, hBandInv, hOrdInv, hPrev,
        curCs, hCsLen, hCs01, hCurPEq, hCsFresh, hCsSep⟩
      have hCurValid : SubLChunkValid sepLByA avBST X selfA curC curP :=
        ⟨curCs, hCsLen, hCs01, hCurPEq, hCsSep⟩
      unfold subLMaskStep
      simp only [bcond_eq_ite, forceNat_eq]
      by_cases hks0 : ksN = 0
      · subst hks0
        simp only [Nat.beq_refl, ↓reduceIte, SubLMaskInv]
        exact subLMask_finish_valid hOnes hSumLen hRevLen hRemEq hPrev hCurValid
      · have hks0b : Nat.beq ksN 0 = false := by simp [hks0]
        simp only [hks0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hrem0 : ksN % 65536 = 0
        · have hrem0b : Nat.beq (ksN % 65536) 0 = true := by simp [hrem0]
          simp only [nat_mod_eq, hrem0b, ↓reduceIte, SubLMaskInv]
          exact subLMask_finish_valid hOnes hSumLen hRevLen hRemEq hPrev hCurValid
        · have hrem0b : Nat.beq (ksN % 65536) 0 = false := by simp [hrem0]
          simp only [nat_mod_eq, hrem0b, Bool.false_eq_true, ↓reduceIte, nat_sub_eq, nat_add_eq,
            nat_div_eq]
          let k := ksN % 65536 - 1
          by_cases hkBound : minK ≤ k ∧ k + 1 ≤ nCols
          · rcases hkBound with ⟨hkMin, hkLt⟩
            have hkBoundF : Bool.not (Bool.and (Nat.ble minK k) (Nat.ble (k + 1) nCols)) = false := by
              simp [hkMin, hkLt]
            change SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
              (if Bool.not (Bool.and (Nat.ble minK k) (Nat.ble (k + 1) nCols)) then .fail else _)
            rw [hkBoundF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hAdv : curC + 1 ≤ k / 64
            · have hAdvT : Nat.ble (curC + 1) (k / 64) = true := Nat.ble_eq.mpr hAdv
              rw [hAdvT]
              simp only [↓reduceIte]
              cases hRemMatch : remBase with
              | nil => exact trivial
              | cons nxtB rBase =>
                  simp only [SubLMaskInv]
                  rw [hRemMatch] at hSumLen hRemEq
                  simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at hSumLen hRemEq
                  rcases hRemEq with ⟨hnxtEq, hrBaseEq⟩
                  refine ⟨by omega, by simp [hRevLen], hrBaseEq, hBandInv,
                    Or.inr ⟨hks0, hrem0, hAdv⟩, ?_, ?_⟩
                  · intro c hc
                    have hrevCons : (curP :: revChunks).reverse = revChunks.reverse ++ [curP] := by simp
                    rw [hrevCons]
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hcLt | rfl
                    · have hcL : c < revChunks.reverse.length := by simpa [hRevLen] using hcLt
                      rw [list_getD_append_left _ _ _ hcL]
                      exact hPrev c hcLt
                    · have hcGe : revChunks.reverse.length ≤ c := by simp [hRevLen]
                      rw [list_getD_append_right _ _ _ hcGe]
                      simpa [hRevLen] using hCurValid
                  · refine ⟨List.replicate 64 1, List.length_replicate, ?_, hnxtEq.trans hOnes, ?_, ?_⟩
                    · intro x hx; rw [List.eq_of_mem_replicate hx]
                    · intro m hm _
                      have hlt : 63 - m < 64 := by omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
                        ite_eq_left_iff.mpr (fun h => absurd hlt h)]
                      rfl
                    · intro m hm h0
                      have hlt : 63 - m < 64 := by omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
                        ite_eq_left_iff.mpr (fun h => absurd hlt h)] at h0
                      simp at h0
            · have hAdvF : Nat.ble (curC + 1) (k / 64) = false := by simp; omega
              rw [hAdvF]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hkChunkEq : k / 64 = curC := by
                rcases hOrdInv with h1 | ⟨_, _, h2⟩ <;> omega
              let a1 := avBST.getD 65537 k
              have ha1Lt : a1 < 65536 := havLt k hkLt
              by_cases ha1Bad : a1 = 65537 ∨ a1 = selfA
              · have ha1BadT : Bool.or (Nat.beq a1 65537) (Nat.beq a1 selfA) = true := by
                  rcases ha1Bad with h1 | h2
                  · simp [h1]
                  · simp [h2]
                change SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
                  (if Bool.or (Nat.beq a1 65537) (Nat.beq a1 selfA) then .fail else _)
                rw [ha1BadT]
                exact trivial
              · push Not at ha1Bad
                rcases ha1Bad with ⟨ha1Ne65537, ha1NeSelf⟩
                have ha1BadF : Bool.or (Nat.beq a1 65537) (Nat.beq a1 selfA) = false := by
                  simp [ha1Ne65537, ha1NeSelf]
                change SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
                  (if Bool.or (Nat.beq a1 65537) (Nat.beq a1 selfA) then .fail else _)
                rw [ha1BadF]
                simp only [Bool.false_eq_true, ↓reduceIte]
                let band := a1 / 256
                have hbandLt : band < 256 := by omega
                let bMask := if Nat.beq band curBand then bandMask else aBands.getD 0 band
                have hbMaskEq : bMask = (sepLByA.getD .empty selfA).getD 0 band := by
                  dsimp only [bMask]
                  by_cases hbc : band = curBand
                  · have hbcT : Nat.beq band curBand = true := by simp [hbc]
                    rw [hbcT]
                    simp only [↓reduceIte]
                    rcases hBandInv with h65536 | hMask
                    · omega
                    · rw [← hbc] at hMask; exact hMask
                  · have hbcF : Nat.beq band curBand = false := by simp [hbc]
                    rw [hbcF, haBands]
                    rfl
                let p2 := pow2_256BST.getD 1 (a1 % 256)
                have hp2Eq : p2 = 2 ^ (a1 % 256) := hp2 (a1 % 256) (Nat.mod_lt _ (by decide))
                by_cases hBit : ((bMask / p2) % 2) = 1
                · have hBitF : Bool.not (Nat.beq ((bMask / p2) % 2) 1) = false := by simp [hBit]
                  change SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
                    (if Bool.not (Nat.beq ((bMask / p2) % 2) 1) then .fail else _)
                  rw [hBitF]
                  simp only [Bool.false_eq_true, ↓reduceIte, SubLMaskInv]
                  have hSepA1 : sepBit sepLByA selfA a1 = true := by
                    unfold sepBit
                    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false,
                      nat_div_eq, nat_mod_eq]
                    refine ⟨Ne.symm ha1NeSelf, ?_⟩
                    rw [testBit_eq_div_pow_mod, ← hp2Eq, ← hbMaskEq, nat_beq_eq_true]
                    exact hBit
                  let m := k % 64
                  have hmLt : m < 64 := Nat.mod_lt k (by decide)
                  have hkDecomp : 64 * curC + m = k := by
                    have := Nat.div_add_mod k 64
                    omega
                  have hIdxLt : 63 - m < curCs.length := by rw [hCsLen]; omega
                  have hCur1 : curCs.getD (63 - m) 0 = 1 :=
                    hCsFresh m hmLt (by omega)
                  have hXkEq : powX64BST.getD 0 (63 - m) = X ^ (63 - m) :=
                    hX (63 - m) (by omega)
                  have hSubEq : curP - powX64BST.getD 0 (63 - m) = evalBase X (curCs.set (63 - m) 0) := by
                    rw [hXkEq, hCurPEq, evalBase_set_zero_add_pow X curCs (63 - m) hIdxLt hCur1,
                      Nat.add_sub_cancel]
                  refine ⟨hSumLen, hRevLen, hRemEq, Or.inr hbMaskEq,
                    Or.inl (by omega), hPrev, curCs.set (63 - m) 0,
                    by rw [List.length_set, hCsLen],
                    list_mem_set_le_one curCs (63 - m) hCs01, hSubEq, ?_, ?_⟩
                  · intro m' hm' hge'
                    rw [list_getD_set_zero, hCsLen]
                    have hneIdx : ¬(63 - m' = 63 - m ∧ 63 - m < 64) := by omega
                    simp only [hneIdx, ↓reduceIte]
                    exact hCsFresh m' hm' (by omega)
                  · intro m' hm' h0'
                    rw [list_getD_set_zero, hCsLen] at h0'
                    by_cases heqIdx : 63 - m' = 63 - m ∧ 63 - m < 64
                    · have hmEq : m' = m := by omega
                      subst hmEq
                      rwa [hkDecomp]
                    · simp only [heqIdx, ↓reduceIte] at h0'
                      exact hCsSep m' hm' h0'
                · have hBitT : Bool.not (Nat.beq ((bMask / p2) % 2) 1) = true := by simp [hBit]
                  change SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
                    (if Bool.not (Nat.beq ((bMask / p2) % 2) 1) then .fail else _)
                  rw [hBitT]
                  exact trivial
          · have hkBoundT : Bool.not (Bool.and (Nat.ble minK k) (Nat.ble (k + 1) nCols)) = true := by
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, nat_ble_eq_false]
              omega
            change SubLMaskInv sepLByA avBST X nChunks allOnes64 selfA
              (if Bool.not (Bool.and (Nat.ble minK k) (Nat.ble (k + 1) nCols)) then .fail else _)
            rw [hkBoundT]
            exact trivial

theorem subLMask_sound {tLoop : BLoop} {sepLByA : BST (BST ℕ)}
    {avBST pow2_256BST powX64BST : BST ℕ}
    {X nCols nChunks allOnes64 selfA ksPacked b0 : ℕ} {rBase chunks : List ℕ}
    (hOnes : allOnes64 = evalBase X (List.replicate 64 1))
    (hBase : b0 :: rBase = List.replicate nChunks allOnes64)
    (havLt : ∀ k < nCols, avBST.getD 65537 k < 65536)
    (hp2 : ∀ off < 256, pow2_256BST.getD 1 off = 2 ^ off)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (hRun : SubLMaskState.toOption
      (iterateBLoop (subLMaskStep selfA nCols avBST pow2_256BST powX64BST (sepLByA.getD .empty selfA))
        tLoop (.cont ksPacked 0 65536 0 0 b0 rBase [])) = some chunks) :
    SubLRowValid sepLByA avBST X nChunks selfA chunks := by
  have hnPos : 0 < nChunks := by
    cases nChunks with
    | zero => simp at hBase
    | succ k => omega
  obtain ⟨k, rfl⟩ : ∃ k, nChunks = k + 1 := ⟨nChunks - 1, by omega⟩
  simp only [List.replicate_succ, List.cons.injEq] at hBase
  rcases hBase with ⟨hb0, hrBase⟩
  exact iterateBLoop_of_toOption SubLMaskState.toOption
    (SubLMaskInv sepLByA avBST X (k + 1) allOnes64 selfA)
    tLoop (.cont ksPacked 0 65536 0 0 b0 rBase []) hRun
    (by
      refine ⟨by simp [hrBase]; omega, rfl, by simp [hrBase], Or.inl rfl, Or.inl (Nat.zero_le _),
        (fun _ hc => nomatch hc), List.replicate 64 1, List.length_replicate, ?_, hb0.trans hOnes,
        ?_, ?_⟩
      · intro x hx; rw [List.eq_of_mem_replicate hx]
      · intro m hm _
        have hlt : 63 - m < 64 := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        rfl
      · intro m hm h0
        have hlt : 63 - m < 64 := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun h => absurd hlt h)] at h0
        simp at h0)
    (subLMaskStep_inv hOnes rfl havLt hp2 hX)
    (fun s hs hopt => by
      cases s with
      | fail => simp [SubLMaskState.toOption] at hopt
      | cont _ _ _ _ _ _ _ _ => simp [SubLMaskState.toOption] at hopt
      | done r => injection hopt with he; rwa [← he])

theorem buildPreL64_sound_aux {tLoop : BLoop} {sepLByA : BST (BST ℕ)}
    {avBST pow2_256BST powX64BST : BST ℕ}
    {X nCols nChunks allOnes64 : ℕ} {baseChunks : List ℕ}
    (hOnes : allOnes64 = evalBase X (List.replicate 64 1))
    (hBase : baseChunks = List.replicate nChunks allOnes64)
    (havLt : ∀ k < nCols, avBST.getD 65537 k < 65536)
    (hp2 : ∀ off < 256, pow2_256BST.getD 1 off = 2 ^ off)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (auHints : List (ℕ × ℕ)) (minA : ℕ) (acc : List (ℕ × List ℕ)) (preLBST : BST (List ℕ))
    (hlen : auHints.length + acc.length ≤ 16383)
    (haccPair : acc.Pairwise (fun p q => q.1 < p.1))
    (haccLt : ∀ p ∈ acc, p.1 < minA)
    (haccVal : ∀ a, assocGetD [] acc.reverse a = [] ∨
      SubLRowValid sepLByA avBST X nChunks a (assocGetD [] acc.reverse a))
    (hEq : buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA
      auHints minA acc = some preLBST) :
    ∀ a, preLBST.getD [] a = [] ∨
      SubLRowValid sepLByA avBST X nChunks a (preLBST.getD [] a) := by
  induction auHints generalizing minA acc preLBST with
  | nil =>
      rw [buildPreL64_nil] at hEq
      injection hEq with hbst
      have hnodup : acc.reverse.Pairwise (fun x y => x.1 < y.1) := by
        rw [List.pairwise_reverse]; exact haccPair
      have hlen' : acc.reverse.length ≤ 16383 := by simpa using hlen
      intro a
      rw [← hbst, revList_eq, List.append_nil, BST.getD_ofSorted acc.reverse hnodup hlen' [] a]
      exact haccVal a
  | cons hd rest ih =>
      rcases hd with ⟨a, ksPacked⟩
      rw [buildPreL64_cons] at hEq
      simp only [bcond_eq_ite] at hEq
      by_cases hmin : minA ≤ a
      · have hminF : Bool.not (Nat.ble minA a) = false := by simp [hmin]
        rw [hminF] at hEq
        simp only [Bool.false_eq_true, ↓reduceIte, nat_add_eq] at hEq
        have hBaseValid : SubLRowValid sepLByA avBST X nChunks a baseChunks := by
          refine ⟨by rw [hBase, List.length_replicate], fun c hc => ?_⟩
          rw [hBase, List.getD_eq_getElem?_getD, List.getElem?_replicate,
            ite_eq_left_iff.mpr (fun h => absurd hc h), Option.getD_some, hOnes]
          exact subLChunkValid_allOnes64 sepLByA avBST X a c
        have pushRow : ∀ (row : List ℕ), SubLRowValid sepLByA avBST X nChunks a row →
            buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA
              rest (a + 1) ((a, row) :: acc) = some preLBST →
            ∀ x, preLBST.getD [] x = [] ∨
              SubLRowValid sepLByA avBST X nChunks x (preLBST.getD [] x) := by
          intro row hRow hRec
          refine ih (a + 1) ((a, row) :: acc) preLBST
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (List.Pairwise.cons (fun p hp => Nat.lt_of_lt_of_le (haccLt p hp) hmin) haccPair)
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp
              · exact Nat.lt_succ_self a
              · exact Nat.lt_trans (Nat.lt_of_lt_of_le (haccLt p hp) hmin) (Nat.lt_succ_self a))
            (fun x => ?_) hRec
          have hnotIn : ∀ p ∈ acc.reverse, p.1 ≠ a := by
            intro p hp hpeq
            exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (haccLt p (List.mem_reverse.mp hp)) hmin) hpeq
          have hrev : ((a, row) :: acc).reverse = acc.reverse ++ [(a, row)] := by simp
          rw [hrev, assocGetD_append_singleton [] row a x acc.reverse hnotIn]
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte]; exact Or.inr hRow
          · simp only [hxa, ↓reduceIte]; exact haccVal x
        by_cases hks0 : ksPacked = 0
        · have hks0T : Nat.beq ksPacked 0 = true := by simp [hks0]
          rw [hks0T] at hEq
          simp only [↓reduceIte] at hEq
          exact pushRow baseChunks hBaseValid hEq
        · have hks0F : Nat.beq ksPacked 0 = false := by simp [hks0]
          rw [hks0F] at hEq
          simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          cases hBaseMatch : baseChunks with
          | nil => rw [hBaseMatch] at hEq; simp at hEq
          | cons b0 rBase =>
              rw [hBaseMatch] at hEq
              dsimp only at hEq
              rw [seqBST_eq] at hEq
              cases hRun : SubLMaskState.toOption
                  (iterateBLoop (subLMaskStep a nCols avBST pow2_256BST powX64BST (sepLByA.getD .empty a))
                    tLoop (.cont ksPacked 0 65536 0 0 b0 rBase [])) with
              | none => rw [hRun] at hEq; simp at hEq
              | some chunks =>
                  rw [hRun] at hEq
                  dsimp only at hEq
                  rw [seqList_eq] at hEq
                  have hChunksValid := subLMask_sound hOnes (hBaseMatch.symm.trans hBase)
                    havLt hp2 hX hRun
                  rw [← hBaseMatch] at hEq
                  exact pushRow chunks hChunksValid hEq
      · have hminT : Bool.not (Nat.ble minA a) = true := by simp; omega
        rw [hminT] at hEq
        simp at hEq

theorem buildPreL64_sound {tLoop : BLoop} {sepLByA : BST (BST ℕ)}
    {avBST pow2_256BST powX64BST : BST ℕ}
    {X nCols nChunks allOnes64 : ℕ} {baseChunks : List ℕ}
    {auHints : List (ℕ × ℕ)} {preLBST : BST (List ℕ)}
    (hOnes : allOnes64 = evalBase X (List.replicate 64 1))
    (hBase : baseChunks = List.replicate nChunks allOnes64)
    (havLt : ∀ k < nCols, avBST.getD 65537 k < 65536)
    (hp2 : ∀ off < 256, pow2_256BST.getD 1 off = 2 ^ off)
    (hX : ∀ i < 65, powX64BST.getD 0 i = X ^ i)
    (hauLen : auHints.length ≤ 16383)
    (hEq : buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA
      auHints 0 [] = some preLBST) :
    ∀ a, preLBST.getD [] a = [] ∨
      SubLRowValid sepLByA avBST X nChunks a (preLBST.getD [] a) :=
  buildPreL64_sound_aux hOnes hBase havLt hp2 hX auHints 0 [] preLBST
    (by simpa using hauLen) List.Pairwise.nil (fun _ hp => nomatch hp)
    (fun _ => Or.inl rfl) hEq

/-! ## `mul4Step`, Kronecker Row Inner Product, and `evalAllBu64` Specification -/

theorem evalBase_one_eq_sum : ∀ (xs : List ℕ), evalBase 1 xs = xs.sum
  | [] => rfl
  | x :: rxs => by simp [evalBase_cons, evalBase_one_eq_sum rxs]

def rowDot64 (Xprev X : ℕ) (preLRow preB : List ℕ) : ℕ :=
  evalBase 1 ((List.range preB.length).map (fun i =>
    ((preLRow.getD i 0 * preB.getD i 0) / Xprev) % X))

private theorem takeDrop4_spec {α : Type} (xs : List α) :
    (takeDrop4 xs).1 ++ (takeDrop4 xs).2 = xs ∧ (takeDrop4 xs).1.length ≤ 4 := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩ <;> simp [takeDrop4]

private theorem lookupBatchRows_spec (preLBST : BST (List ℕ)) :
    ∀ (as : List ℕ) (rows : List (List ℕ)),
      lookupBatchRows preLBST as = some rows →
      rows = as.map (fun a => preLBST.getD [] a) ∧ ∀ a ∈ as, preLBST.getD [] a ≠ []
  | [], rows, h => by
      simp only [lookupBatchRows, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ ha => nomatch ha⟩
  | a :: ras, rows, h => by
      rw [lookupBatchRows_cons] at h
      by_cases hemp : (preLBST.getD [] a).isEmpty
      · simp [hemp] at h
      · simp only [bcond_eq_ite, hemp, Bool.false_eq_true, ↓reduceIte] at h
        cases hRec : lookupBatchRows preLBST ras with
        | none => rw [hRec] at h; simp at h
        | some rs =>
            rw [hRec] at h
            injection h with hEq
            subst hEq
            rcases lookupBatchRows_spec preLBST ras rs hRec with ⟨hrsEq, hrsNe⟩
            refine ⟨by simp [hrsEq], fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · intro hnil; simp [hnil] at hemp
            · exact hrsNe x hx'

private theorem pushBatchPairs_map_spec (f : ℕ → ℕ) :
    ∀ (as : List ℕ) (acc : List (ℕ × ℕ)),
      (pushBatchPairs as (as.map f) acc).reverse =
        acc.reverse ++ as.map (fun a => (a, f a + 1))
  | [], acc => by simp [pushBatchPairs]
  | a :: ras, acc => by
      rw [List.map_cons, pushBatchPairs_cons]
      simp only [forceNat_eq, nat_add_eq]
      rw [pushBatchPairs_map_spec f ras ((a, f a + 1) :: acc)]
      simp [List.append_assoc]

private def Mul4Inv (Xprev X : ℕ) (preB : List ℕ) (preLBST : BST (List ℕ))
    (qAs0 : List ℕ) : Mul4State → Prop
  | .fail => True
  | .done pairs =>
      (∀ a ∈ qAs0, preLBST.getD [] a ≠ []) ∧
      pairs = qAs0.map (fun a => (a, rowDot64 Xprev X (preLBST.getD [] a) preB + 1))
  | .cont qAs revPairs =>
      ∃ doneAs : List ℕ,
        doneAs ++ qAs = qAs0 ∧
        (∀ a ∈ doneAs, preLBST.getD [] a ≠ []) ∧
        revPairs.reverse = doneAs.map (fun a => (a, rowDot64 Xprev X (preLBST.getD [] a) preB + 1))

private theorem mul4Step_inv {Xprev X Z : ℕ} {preB : List ℕ} {preLBST : BST (List ℕ)}
    {qAs0 : List ℕ} (hZ : 0 < Z)
    (hBound : ∀ a, preLBST.getD [] a ≠ [] →
      ∀ c < preB.length, (preLBST.getD [] a).getD c 0 * preB.getD c 0 < Z)
    (s : Mul4State) (hs : Mul4Inv Xprev X preB preLBST qAs0 s) :
    Mul4Inv Xprev X preB preLBST qAs0 (mul4Step Xprev X Z preB preLBST s) := by
  cases s with
  | fail => exact trivial
  | done p => exact hs
  | cont qAs revPairs =>
      rcases hs with ⟨doneAs, hAppEq, hDoneNe, hRevEq⟩
      cases qAs with
      | nil =>
          simp only [mul4Step, Mul4Inv, revList_eq, List.append_nil]
          rw [List.append_nil] at hAppEq
          subst hAppEq
          exact ⟨hDoneNe, hRevEq⟩
      | cons a0 qRest =>
          unfold mul4Step
          simp only [bcond_eq_ite, seqProd_eq, seqList_eq]
          change Mul4Inv Xprev X preB preLBST qAs0
            (let (batchAs, restAs) := takeDrop4 (a0 :: qRest)
             match lookupBatchRows preLBST batchAs with
             | none => .fail
             | some batchRows =>
                 let initAcc := repVal (lenList batchAs 0) 0
                 let zs := dotBatch64 Xprev X Z batchRows preB initAcc
                 let revPairs' := pushBatchPairs batchAs zs revPairs
                 if restAs.isEmpty = true then .done (revList revPairs' [])
                 else .cont restAs revPairs')
          rcases htd : takeDrop4 (a0 :: qRest) with ⟨batchAs, restAs⟩
          have htdSpec := takeDrop4_spec (a0 :: qRest)
          rw [htd] at htdSpec
          rcases htdSpec with ⟨hBatchApp, hBatchLen4⟩
          dsimp only at hBatchApp hBatchLen4 ⊢
          cases hLook : lookupBatchRows preLBST batchAs with
          | none => exact trivial
          | some batchRows =>
              dsimp only
              rcases lookupBatchRows_spec preLBST batchAs batchRows hLook with ⟨hRowsEq, hBatchNe⟩
              have hRowsLen4 : batchRows.length ≤ 4 := by simp [hRowsEq, hBatchLen4]
              have hInitEq : repVal (lenList batchAs 0) 0 = List.replicate batchRows.length 0 := by
                rw [repVal_eq_replicate, lenList_eq, Nat.add_zero, hRowsEq, List.length_map]
              have hDotBound : ∀ i < preB.length, ∀ r ∈ batchRows, r.getD i 0 * preB.getD i 0 < Z := by
                intro i hi r hr
                rw [hRowsEq] at hr
                rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
                exact hBound a (hBatchNe a ha) i hi
              have hZsEq : dotBatch64 Xprev X Z batchRows preB (repVal (lenList batchAs 0) 0) =
                  batchAs.map (fun a => rowDot64 Xprev X (preLBST.getD [] a) preB) := by
                rw [hInitEq, dotBatch64_spec Xprev X Z hZ preB batchRows
                  (List.replicate batchRows.length 0) hRowsLen4 (List.length_replicate) hDotBound]
                apply List.ext_getElem
                · simp [hRowsEq]
                · intro m hm1 hm2
                  simp only [List.length_map, List.length_range, hRowsEq] at hm1 hm2
                  simp only [List.getElem_map, List.getElem_range]
                  have hZeroGet : (List.replicate batchRows.length 0).getD m 0 = 0 := by
                    have hmR : m < batchRows.length := by simpa [hRowsEq] using hm1
                    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
                      ite_eq_left_iff.mpr (fun h => absurd hmR h)]
                    rfl
                  have hRowGet : batchRows.getD m [] = preLBST.getD [] batchAs[m] := by
                    rw [hRowsEq, list_getD_eq_getElem _ [] (by simpa using hm1), List.getElem_map]
                  rw [hZeroGet, Nat.zero_add, hRowGet]
                  rfl
              let revPairs' := pushBatchPairs batchAs
                (dotBatch64 Xprev X Z batchRows preB (repVal (lenList batchAs 0) 0)) revPairs
              have hRev'Eq : revPairs'.reverse =
                  (doneAs ++ batchAs).map (fun a => (a, rowDot64 Xprev X (preLBST.getD [] a) preB + 1)) := by
                dsimp only [revPairs']
                rw [hZsEq, pushBatchPairs_map_spec, hRevEq, List.map_append]
              have hDone'Ne : ∀ a ∈ doneAs ++ batchAs, preLBST.getD [] a ≠ [] := by
                intro a ha
                rcases List.mem_append.mp ha with ha | ha
                · exact hDoneNe a ha
                · exact hBatchNe a ha
              by_cases hRestEmp : restAs.isEmpty
              · simp only [hRestEmp, ↓reduceIte, Mul4Inv, revList_eq, List.append_nil]
                have hRestNil : restAs = [] := List.isEmpty_iff.mp hRestEmp
                rw [hRestNil, List.append_nil] at hBatchApp
                have hAllEq : doneAs ++ batchAs = qAs0 := by
                  rw [hBatchApp]; exact hAppEq
                rw [← hAllEq]
                exact ⟨hDone'Ne, hRev'Eq⟩
              · simp only [hRestEmp, Bool.false_eq_true, ↓reduceIte, Mul4Inv]
                refine ⟨doneAs ++ batchAs, ?_, hDone'Ne, hRev'Eq⟩
                rw [List.append_assoc, hBatchApp, hAppEq]

theorem mul4_sound {tLoop : BLoop} {Xprev X Z : ℕ} {preB : List ℕ} {preLBST : BST (List ℕ)}
    {qAs0 : List ℕ} {azPairs : List (ℕ × ℕ)} (hZ : 0 < Z)
    (hBound : ∀ a, preLBST.getD [] a ≠ [] →
      ∀ c < preB.length, (preLBST.getD [] a).getD c 0 * preB.getD c 0 < Z)
    (hRun : Mul4State.toOption
      (iterateBLoop (mul4Step Xprev X Z preB preLBST) tLoop (.cont qAs0 [])) = some azPairs) :
    (∀ a ∈ qAs0, preLBST.getD [] a ≠ []) ∧
    azPairs = qAs0.map (fun a => (a, rowDot64 Xprev X (preLBST.getD [] a) preB + 1)) :=
  iterateBLoop_of_toOption Mul4State.toOption
    (Mul4Inv Xprev X preB preLBST qAs0)
    tLoop (.cont qAs0 []) hRun
    ⟨[], rfl, (fun _ ha => nomatch ha), rfl⟩
    (mul4Step_inv hZ hBound)
    (fun s hs hopt => by cases s <;> simp_all [Mul4State.toOption, Mul4Inv])

private def SubRLeInv (nChunks : ℕ) (wTot : List ℕ) : SubRState → Prop
  | .fail => True
  | .done preB => preB.length = nChunks ∧ ∀ c < nChunks, preB.getD c 0 ≤ wTot.getD c 0
  | .cont _ acc => acc.length = nChunks ∧ ∀ c < nChunks, acc.getD c 0 ≤ wTot.getD c 0

theorem subR_le_wTot {tLoop : BLoop} {selfB nChunks : ℕ} {wPolyBST : BST (List ℕ)}
    {sepRPackedN : ℕ} {wTot preB : List ℕ}
    (hwLen : wTot.length = nChunks)
    (hRun : SubRState.toOption
      (iterateBLoop (subRStep selfB wPolyBST) tLoop (.cont sepRPackedN wTot)) = some preB) :
    preB.length = nChunks ∧ ∀ c < nChunks, preB.getD c 0 ≤ wTot.getD c 0 :=
  iterateBLoop_of_toOption SubRState.toOption (SubRLeInv nChunks wTot)
    tLoop (.cont sepRPackedN wTot) hRun
    ⟨hwLen, fun _ _ => le_refl _⟩
    (fun s hs => by
      cases s with
      | fail => exact trivial
      | done _ => exact hs
      | cont n acc =>
          rcases hs with ⟨hLen, hLe⟩
          unfold subRStep
          simp only [bcond_eq_ite, seqList_eq]
          cases hn0 : Nat.beq n 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr0 : Nat.beq (Nat.mod n 65536) 0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [forceNat_eq]
              cases hsB : Nat.beq (Nat.sub (Nat.mod n 65536) 1) selfB
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hwp : (wPolyBST.getD [] (Nat.sub (Nat.mod n 65536) 1)).isEmpty
                · simp only [Bool.false_eq_true, ↓reduceIte, SubRLeInv]
                  refine ⟨by rw [zipSubList_length]; exact hLen, fun c hc => ?_⟩
                  rw [zipSubList_getD]
                  exact le_trans (Nat.sub_le _ _) (hLe c hc)
                · simp only [↓reduceIte]; exact ⟨hLen, hLe⟩
              · simp only [↓reduceIte]; exact trivial
            · simp only [↓reduceIte]; exact ⟨hLen, hLe⟩
          · simp only [↓reduceIte]; exact ⟨hLen, hLe⟩)
    (fun s hs hopt => by
      cases s with
      | fail => simp [SubRState.toOption] at hopt
      | cont _ _ => simp [SubRState.toOption] at hopt
      | done r => injection hopt with he; rwa [← he])

private theorem list_sum_map_add {α : Type} (f g : α → ℕ) :
    ∀ (xs : List α), (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: rxs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_add f g rxs]
      omega

private theorem list_sum_map_zero {α : Type} :
    ∀ (xs : List α), (xs.map (fun _ => 0)).sum = 0
  | [] => rfl
  | _ :: rxs => by simp

private theorem list_sum_range_ite (F : ℕ → ℕ) (k : ℕ) :
    ∀ (n : ℕ), ((List.range n).map (fun m => if m = k then F m else 0)).sum =
      if k < n then F k else 0
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, list_sum_range_ite F k n]
      simp only [List.map_singleton, List.sum_singleton]
      by_cases hkn : k < n
      · have hne : n ≠ k := by omega
        have hklt : k < n + 1 := by omega
        simp [hkn, hne, hklt]
      · by_cases heq : n = k
        · subst heq; simp
        · have hnotlt : ¬(k < n + 1) := by omega
          simp [hkn, heq, hnotlt]

private theorem sum_range64_mul_wCoeffAll (powBBST : BST ℕ) (c : ℕ) (g : ℕ → ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)),
      ((List.range 64).map (fun m => g m * wCoeffAll ts powBBST c m)).sum =
        ((ts.filter (fun t => decide (t.2.1 / 64 = c))).map
          (fun t => g (t.2.1 % 64) * powBBST.getD 0 t.2.2)).sum
  | [] => by
      have h0 : (List.range 64).map (fun m => g m * wCoeffAll [] powBBST c m) =
          (List.range 64).map (fun _ => 0) := by
        apply List.map_congr_left
        intro m _
        simp [wCoeffAll]
      rw [h0, list_sum_map_zero]
      rfl
  | t :: tl => by
      have hStep : (List.range 64).map (fun m => g m * wCoeffAll (t :: tl) powBBST c m) =
          (List.range 64).map (fun m =>
            (if t.2.1 = 64 * c + m then g m * powBBST.getD 0 t.2.2 else 0) +
              g m * wCoeffAll tl powBBST c m) := by
        apply List.map_congr_left
        intro m _
        simp only [wCoeffAll, List.filter_cons]
        by_cases hm : t.2.1 = 64 * c + m
        · simp [hm, Nat.left_distrib]
        · simp [hm]
      rw [hStep, list_sum_map_add, sum_range64_mul_wCoeffAll powBBST c g tl]
      by_cases hdiv : t.2.1 / 64 = c
      · have hHead : (List.range 64).map
            (fun m => if t.2.1 = 64 * c + m then g m * powBBST.getD 0 t.2.2 else 0) =
            (List.range 64).map
              (fun m => if m = t.2.1 % 64 then g m * powBBST.getD 0 t.2.2 else 0) := by
          apply List.map_congr_left
          intro m hm
          have hmLt : m < 64 := List.mem_range.mp hm
          have hiff : t.2.1 = 64 * c + m ↔ m = t.2.1 % 64 := by
            have := Nat.div_add_mod t.2.1 64
            omega
          by_cases h1 : t.2.1 = 64 * c + m
          · have h2 : m = t.2.1 % 64 := hiff.mp h1
            rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
              ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          · have h2 : m ≠ t.2.1 % 64 := fun h => h1 (hiff.mpr h)
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h h2)]
        have hmodLt : t.2.1 % 64 < 64 := Nat.mod_lt _ (by decide)
        rw [hHead, list_sum_range_ite _ (t.2.1 % 64) 64,
          ite_eq_left_iff.mpr (fun h => absurd hmodLt h), List.filter_cons]
        have hdecT : decide (t.2.1 / 64 = c) = true := decide_eq_true hdiv
        rw [hdecT]
        rfl
      · have hHead0 : (List.range 64).map
            (fun m => if t.2.1 = 64 * c + m then g m * powBBST.getD 0 t.2.2 else 0) =
            (List.range 64).map (fun _ => 0) := by
          apply List.map_congr_left
          intro m hm
          have hmLt : m < 64 := List.mem_range.mp hm
          have hne : t.2.1 ≠ 64 * c + m := by omega
          simp [hne]
        rw [hHead0, list_sum_map_zero, Nat.zero_add, List.filter_cons]
        simp only [hdiv, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem sum_range_filter_div64 (nChunks : ℕ) (F : (ℕ × ℕ × ℕ) → ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)),
      (∀ t ∈ ts, t.2.1 / 64 < nChunks) →
      ((List.range nChunks).map (fun c =>
        ((ts.filter (fun t => decide (t.2.1 / 64 = c))).map F).sum)).sum =
        (ts.map F).sum
  | [], _ => by simp
  | t :: tl, hlt => by
      have htLt : t.2.1 / 64 < nChunks := hlt t List.mem_cons_self
      have htlLt : ∀ x ∈ tl, x.2.1 / 64 < nChunks :=
        fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hStep : (List.range nChunks).map (fun c =>
          (((t :: tl).filter (fun x => decide (x.2.1 / 64 = c))).map F).sum) =
          (List.range nChunks).map (fun c =>
            (if c = t.2.1 / 64 then F t else 0) +
              ((tl.filter (fun x => decide (x.2.1 / 64 = c))).map F).sum) := by
        apply List.map_congr_left
        intro c _
        by_cases hc : c = t.2.1 / 64
        · subst hc; simp
        · have hne : t.2.1 / 64 ≠ c := Ne.symm hc
          simp [hc, hne]
      rw [hStep, list_sum_map_add, list_sum_range_ite (fun _ => F t) (t.2.1 / 64) nChunks,
        sum_range_filter_div64 nChunks F tl htlLt]
      simp [htLt]

private theorem wCoeffAll_range64_sum_le (powBBST : BST ℕ) (c : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) :
    ((List.range 64).map (wCoeffAll ts powBBST c)).sum ≤
      (ts.map (fun t => powBBST.getD 0 t.2.2)).sum := by
  have h1 : (List.range 64).map (wCoeffAll ts powBBST c) =
      (List.range 64).map (fun m => 1 * wCoeffAll ts powBBST c m) := by
    apply List.map_congr_left; intro m _; simp
  rw [h1, sum_range64_mul_wCoeffAll]
  simp only [Nat.one_mul]
  exact filter_map_sum_le_aux _ _ ts
where
  filter_map_sum_le_aux {α : Type} (p : α → Bool) (f : α → ℕ) :
      ∀ (xs : List α), ((xs.filter p).map f).sum ≤ (xs.map f).sum
    | [] => le_refl 0
    | x :: rxs => by
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        have ih := filter_map_sum_le_aux p f rxs
        cases p x <;> simp <;> omega

private theorem filter_map_sum_le {α : Type} (p : α → Bool) (f : α → ℕ) :
    ∀ (xs : List α), ((xs.filter p).map f).sum ≤ (xs.map f).sum
  | [] => le_refl 0
  | x :: rxs => by
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have ih := filter_map_sum_le p f rxs
      cases p x <;> simp <;> omega

def ZEntryValid (sepLByA : BST (BST ℕ)) (avBST powBBST sepRPacked : BST ℕ)
    (allTriples : List (ℕ × ℕ × ℕ)) (a b zv1 : ℕ) : Prop :=
  b ∉ decodeU16 (sepRPacked.getD 0 b) ∧
  ∃ wt : (ℕ × ℕ × ℕ) → ℕ,
    (∀ t ∈ allTriples, wt t ≤ 1) ∧
    (∀ t ∈ allTriples, wt t = 0 →
      sepBit sepLByA a (avBST.getD 65537 t.2.1) = true ∨
      t.1 ∈ decodeU16 (sepRPacked.getD 0 b)) ∧
    zv1 - 1 = (allTriples.map (fun t => wt t * powBBST.getD 0 t.2.2)).sum

private theorem filter_not_mem_wt_sum_eq (sepRB : List ℕ) (f g : (ℕ × ℕ × ℕ) → ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)),
      (((ts.filter (fun t => decide (t.1 ∉ sepRB))).map (fun t => f t * g t)).sum) =
        (ts.map (fun t => (if t.1 ∈ sepRB then 0 else f t) * g t)).sum
  | [] => rfl
  | t :: tl => by
      have ih := filter_not_mem_wt_sum_eq sepRB f g tl
      rw [List.filter_cons]
      by_cases hmem : t.1 ∈ sepRB
      · have hd : decide (t.1 ∉ sepRB) = false := decide_eq_false (not_not.mpr hmem)
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, List.sum_cons, hmem,
          Nat.zero_mul, Nat.zero_add]
      · have hd : decide (t.1 ∉ sepRB) = true := decide_eq_true hmem
        rw [hd]
        simp only [↓reduceIte, List.map_cons, List.sum_cons, ih, hmem]

private theorem rowDot64_as_triple_sum {sepLByA : BST (BST ℕ)} {avBST powBBST : BST ℕ}
    {Xprev X nCols nChunks a : ℕ} {preLRow preB sepRB : List ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)}
    (hX2 : 2 ≤ X)
    (hXprev : Xprev = X ^ 63)
    (hChunks : nChunks = (nCols + 63) / 64)
    (hTriplesCol : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X)
    (hRowL : SubLRowValid sepLByA avBST X nChunks a preLRow)
    (hPreBLen : preB.length = nChunks)
    (hPreBGet : ∀ c < nChunks, preB.getD c 0 =
      evalBase X ((List.range 64).map
        (wCoeffAll (allTriples.filter (fun t => decide (t.1 ∉ sepRB))) powBBST c))) :
    ∃ wt : (ℕ × ℕ × ℕ) → ℕ,
      (∀ t ∈ allTriples, wt t ≤ 1) ∧
      (∀ t ∈ allTriples, wt t = 0 →
        sepBit sepLByA a (avBST.getD 65537 t.2.1) = true ∨ t.1 ∈ sepRB) ∧
      rowDot64 Xprev X preLRow preB =
        (allTriples.map (fun t => wt t * powBBST.getD 0 t.2.2)).sum := by
  classical
  let csOf (c : ℕ) : List ℕ :=
    if hc : c < nChunks then Classical.choose (hRowL.2 c hc) else List.replicate 64 1
  have hCsSpec : ∀ c (hc : c < nChunks),
      (csOf c).length = 64 ∧
      (∀ x ∈ csOf c, x ≤ 1) ∧
      preLRow.getD c 0 = evalBase X (csOf c) ∧
      (∀ m < 64, (csOf c).getD (63 - m) 0 = 0 →
        sepBit sepLByA a (avBST.getD 65537 (64 * c + m)) = true) := by
    intro c hc
    have hEq : csOf c = Classical.choose (hRowL.2 c hc) := by
      simp only [csOf, hc, ↓reduceDIte]
    rw [hEq]
    exact Classical.choose_spec (hRowL.2 c hc)
  let wt (t : ℕ × ℕ × ℕ) : ℕ :=
    if t.1 ∈ sepRB then 0 else (csOf (t.2.1 / 64)).getD (63 - t.2.1 % 64) 0
  refine ⟨wt, ?_, ?_, ?_⟩
  · intro t ht
    dsimp only [wt]
    by_cases hmem : t.1 ∈ sepRB
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have hkLt : t.2.1 < nCols := hTriplesCol t ht
      have hcLt : t.2.1 / 64 < nChunks := by omega
      rcases hCsSpec (t.2.1 / 64) hcLt with ⟨hLen64, h01, _, _⟩
      have hIdxLt : 63 - t.2.1 % 64 < (csOf (t.2.1 / 64)).length := by rw [hLen64]; omega
      rw [list_getD_eq_getElem _ 0 hIdxLt]
      exact h01 _ (List.getElem_mem hIdxLt)
  · intro t ht hwt0
    dsimp only [wt] at hwt0
    by_cases hmem : t.1 ∈ sepRB
    · exact Or.inr hmem
    · simp only [hmem, ↓reduceIte] at hwt0
      have hkLt : t.2.1 < nCols := hTriplesCol t ht
      have hcLt : t.2.1 / 64 < nChunks := by omega
      rcases hCsSpec (t.2.1 / 64) hcLt with ⟨_, _, _, hSep⟩
      have hmLt : t.2.1 % 64 < 64 := Nat.mod_lt _ (by decide)
      have hSep' := hSep (t.2.1 % 64) hmLt hwt0
      have hkEq : 64 * (t.2.1 / 64) + t.2.1 % 64 = t.2.1 := Nat.div_add_mod t.2.1 64
      rw [hkEq] at hSep'
      exact Or.inl hSep'
  · unfold rowDot64
    rw [hPreBLen, evalBase_one_eq_sum]
    let filtered := allTriples.filter (fun t => decide (t.1 ∉ sepRB))
    have hChunkEq : (List.range nChunks).map
        (fun c => ((preLRow.getD c 0 * preB.getD c 0) / Xprev) % X) =
        (List.range nChunks).map (fun c =>
          ((filtered.filter (fun t => decide (t.2.1 / 64 = c))).map
            (fun t => (csOf (t.2.1 / 64)).getD (63 - t.2.1 % 64) 0 * powBBST.getD 0 t.2.2)).sum) := by
      apply List.map_congr_left
      intro c hcMem
      have hc : c < nChunks := List.mem_range.mp hcMem
      rcases hCsSpec c hc with ⟨hLen64, h01, hPreLEq, _⟩
      let ys := (List.range 64).map (wCoeffAll filtered powBBST c)
      have hysLen : ys.length = 64 := by simp [ys]
      have hysSum : ys.sum < X := by
        calc ys.sum ≤ (filtered.map (fun t => powBBST.getD 0 t.2.2)).sum :=
              wCoeffAll_range64_sum_le powBBST c filtered
          _ ≤ (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum :=
              filter_map_sum_le _ _ allTriples
          _ < X := hSumLtX
      rw [hPreLEq, hPreBGet c hc, hXprev]
      have hKron := (kronecker64_dot_spec hX2 hLen64 hysLen h01 hysSum).2
      rw [hKron, evalBase_one_eq_sum]
      have hysGet : (List.range 64).map (fun r => (csOf c).getD (63 - r) 0 * ys.getD r 0) =
          (List.range 64).map (fun r => (csOf c).getD (63 - r) 0 * wCoeffAll filtered powBBST c r) := by
        apply List.map_congr_left
        intro r hrMem
        have hr : r < 64 := List.mem_range.mp hrMem
        have hrL : r < ys.length := by rw [hysLen]; exact hr
        rw [list_getD_eq_getElem ys 0 hrL]
        simp [ys]
      rw [hysGet, sum_range64_mul_wCoeffAll]
      congr 1
      rw [List.map_inj_left]
      intro t ht
      have htc : t.2.1 / 64 = c := by
        simpa using (List.mem_filter.mp ht).2
      rw [htc]
    rw [hChunkEq]
    have hFiltChunk : ∀ t ∈ filtered, t.2.1 / 64 < nChunks := by
      intro t ht
      have hk := hTriplesCol t (List.mem_of_mem_filter ht)
      omega
    rw [sum_range_filter_div64 nChunks _ filtered hFiltChunk]
    exact filter_not_mem_wt_sum_eq sepRB
      (fun t => (csOf (t.2.1 / 64)).getD (63 - t.2.1 % 64) 0)
      (fun t => powBBST.getD 0 t.2.2) allTriples

theorem evalAllBu64_sound_aux {tUnpack tLoop : BLoop} {sepLByA : BST (BST ℕ)}
    {avBST powBBST sepRPacked : BST ℕ} {wPolyBST preLBST : BST (List ℕ)}
    {Xprev X Z nCols nChunks : ℕ} {wTot : List ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)}
    (hX2 : 2 ≤ X)
    (hXprev : Xprev = X ^ 63)
    (hZ : Z = X ^ 64 * X ^ 64)
    (hChunks : nChunks = (nCols + 63) / 64)
    (hnChunks : 0 < nChunks)
    (hTriplesCol : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X)
    (hwLen : wTot.length = nChunks)
    (hwGet : ∀ c < nChunks, wTot.getD c 0 =
      evalBase X ((List.range 64).map (wCoeffAll allTriples powBBST c)))
    (hwPoly : ∀ b1,
      (wPolyBST.getD [] b1 = [] ∧ allTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
      ((wPolyBST.getD [] b1).length = nChunks ∧
        ∀ c < nChunks, (wPolyBST.getD [] b1).getD c 0 =
          evalBase X ((List.range 64).map
            (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c))))
    (hPreL : ∀ a, preLBST.getD [] a = [] ∨
      SubLRowValid sepLByA avBST X nChunks a (preLBST.getD [] a))
    (buGroups : List (ℕ × ℕ)) (minB : ℕ) (acc : List (ℕ × BST ℕ)) (zByBBST : BST (BST ℕ))
    (hlen : buGroups.length + acc.length ≤ 16383)
    (haccPair : acc.Pairwise (fun p q => q.1 < p.1))
    (haccLt : ∀ p ∈ acc, p.1 < minB)
    (haccVal : ∀ b a, (decodeU16 (sepRPacked.getD 0 b)).Nodup →
      (assocGetD .empty acc.reverse b).getD 0 a ≠ 0 →
      ZEntryValid sepLByA avBST powBBST sepRPacked allTriples a b
        ((assocGetD .empty acc.reverse b).getD 0 a))
    (hEq : evalAllBu64 tUnpack tLoop Xprev X Z wTot wPolyBST sepRPacked preLBST
      buGroups minB acc = some zByBBST) :
    ∀ b a, (decodeU16 (sepRPacked.getD 0 b)).Nodup →
      (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      ZEntryValid sepLByA avBST powBBST sepRPacked allTriples a b
        ((zByBBST.getD .empty b).getD 0 a) := by
  induction buGroups generalizing minB acc zByBBST with
  | nil =>
      rw [evalAllBu64_nil] at hEq
      injection hEq with hbst
      have hnodup : acc.reverse.Pairwise (fun x y => x.1 < y.1) := by
        rw [List.pairwise_reverse]; exact haccPair
      have hlen' : acc.reverse.length ≤ 16383 := by simpa using hlen
      intro b a hNodupB hNe0
      have hGet : zByBBST.getD .empty b = assocGetD .empty acc.reverse b := by
        rw [← hbst, revList_eq, List.append_nil, BST.getD_ofSorted acc.reverse hnodup hlen' .empty b]
      rw [hGet] at hNe0 ⊢
      exact haccVal b a hNodupB hNe0
  | cons hd rest ih =>
      rcases hd with ⟨b, qAsPacked⟩
      rw [evalAllBu64_cons] at hEq
      simp only [bcond_eq_ite] at hEq
      by_cases hmin : minB ≤ b
      · have hminF : Bool.not (Nat.ble minB b) = false := by simp [hmin]
        rw [hminF] at hEq
        simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        cases hUnp : unpackU16With tUnpack qAsPacked with
        | none => rw [hUnp] at hEq; simp at hEq
        | some qAs =>
            rw [hUnp] at hEq
            dsimp only at hEq
            by_cases hqOk : ¬qAs.isEmpty ∧ isStrictAsc qAs 0 = true ∧ lenList qAs 0 ≤ 8191
            · rcases hqOk with ⟨hqNonEmp, hqStrict, hqLen⟩
              have hqBadF : Bool.or qAs.isEmpty
                  (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))) = false := by
                rw [Nat.ble_eq.mpr hqLen, hqStrict]
                cases hEmpB : qAs.isEmpty
                · rfl
                · exact absurd hEmpB hqNonEmp
              rw [hqBadF] at hEq
              simp only [Bool.false_eq_true, ↓reduceIte] at hEq
              cases hSubR : SubRState.toOption
                  (iterateBLoop (subRStep b wPolyBST) tLoop (.cont (sepRPacked.getD 0 b) wTot)) with
              | none => rw [hSubR] at hEq; simp at hEq
              | some preB =>
                  rw [hSubR] at hEq
                  dsimp only at hEq
                  rw [seqList_eq] at hEq
                  rcases subR_le_wTot hwLen hSubR with ⟨hPreBLen, hPreBLe⟩
                  have hZPos : 0 < Z := by
                    rw [hZ]; positivity
                  have hMulBound : ∀ a, preLBST.getD [] a ≠ [] →
                      ∀ c < preB.length, (preLBST.getD [] a).getD c 0 * preB.getD c 0 < Z := by
                    intro a haNe c hcPre
                    have hc : c < nChunks := by omega
                    rcases hPreL a with hNil | hValid
                    · exact absurd hNil haNe
                    · rcases hValid.2 c hc with ⟨cs, hcsLen, hcs01, hPreLEq, _⟩
                      have hXpos : 0 < X := by omega
                      have hPLT : (preLBST.getD [] a).getD c 0 < X ^ 64 := by
                        rw [hPreLEq, ← hcsLen]
                        exact evalBase_lt_pow hXpos (fun x hx => lt_of_le_of_lt (hcs01 x hx) hX2)
                      have hWLT : preB.getD c 0 < X ^ 64 := by
                        calc preB.getD c 0 ≤ wTot.getD c 0 := hPreBLe c hc
                          _ = evalBase X ((List.range 64).map (wCoeffAll allTriples powBBST c)) :=
                              hwGet c hc
                          _ < X ^ 64 := by
                              have h64 : ((List.range 64).map (wCoeffAll allTriples powBBST c)).length = 64 := by simp
                              rw [← h64]
                              refine evalBase_lt_pow hXpos (fun y hy => ?_)
                              exact lt_of_le_of_lt (le_trans (list_mem_le_sum hy)
                                (wCoeffAll_range64_sum_le powBBST c allTriples)) hSumLtX
                      rw [hZ]
                      exact Nat.mul_lt_mul_of_lt_of_lt hPLT hWLT
                  cases hMul : Mul4State.toOption
                      (iterateBLoop (mul4Step Xprev X Z preB preLBST) tLoop (.cont qAs [])) with
                  | none => rw [hMul] at hEq; simp at hEq
                  | some azPairs =>
                      rw [hMul] at hEq
                      dsimp only at hEq
                      rw [seqBST_eq, nat_add_eq] at hEq
                      rcases mul4_sound hZPos hMulBound hMul with ⟨hqAsNonEmptyRow, hazEq⟩
                      let inner := BST.ofSorted azPairs
                      refine ih (b + 1) ((b, inner) :: acc) zByBBST
                        (by simp only [List.length_cons] at hlen ⊢; omega)
                        (List.Pairwise.cons (fun p hp => Nat.lt_of_lt_of_le (haccLt p hp) hmin) haccPair)
                        (fun p hp => by
                          rcases List.mem_cons.mp hp with rfl | hp
                          · exact Nat.lt_succ_self b
                          · exact Nat.lt_trans (Nat.lt_of_lt_of_le (haccLt p hp) hmin) (Nat.lt_succ_self b))
                        (fun x a hNodupX hNe0 => ?_) hEq
                      have hnotIn : ∀ p ∈ acc.reverse, p.1 ≠ b := by
                        intro p hp hpeq
                        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (haccLt p (List.mem_reverse.mp hp)) hmin) hpeq
                      have hrev : ((b, inner) :: acc).reverse = acc.reverse ++ [(b, inner)] := by simp
                      rw [hrev, assocGetD_append_singleton .empty inner b x acc.reverse hnotIn] at hNe0 ⊢
                      by_cases hxb : x = b
                      · subst hxb
                        simp only [↓reduceIte] at hNe0 ⊢
                        rcases subR_sound hnChunks hwLen hwGet hwPoly hNodupX hSubR with
                          ⟨hSelfNotIn, _, hPreBExact⟩
                        have hqPair : qAs.Pairwise (· < ·) := (isStrictAsc_spec hqStrict).2
                        have hazPair : azPairs.Pairwise (fun p q => p.1 < q.1) := by
                          rw [hazEq, List.pairwise_map]
                          exact hqPair
                        have hazLen : azPairs.length ≤ 16383 := by
                          rw [lenList_eq, Nat.add_zero] at hqLen
                          rw [hazEq, List.length_map]
                          omega
                        have hInGet : inner.getD 0 a = assocGetD 0 azPairs a :=
                          BST.getD_ofSorted azPairs hazPair hazLen 0 a
                        rw [hInGet] at hNe0 ⊢
                        have hMemAz : (a, assocGetD 0 azPairs a) ∈ azPairs :=
                          mem_of_assocGetD_ne 0 hNe0
                        rw [hazEq] at hMemAz
                        rcases List.mem_map.mp hMemAz with ⟨a', ha'Mem, ha'PairEq⟩
                        simp only [Prod.mk.injEq] at ha'PairEq
                        rcases ha'PairEq with ⟨rfl, hValEq⟩
                        have haNeNil : preLBST.getD [] a' ≠ [] := hqAsNonEmptyRow a' ha'Mem
                        have haValid : SubLRowValid sepLByA avBST X nChunks a' (preLBST.getD [] a') := by
                          rcases hPreL a' with hNil | hVal
                          · exact absurd hNil haNeNil
                          · exact hVal
                        rcases rowDot64_as_triple_sum hX2 hXprev hChunks hTriplesCol hSumLtX
                          haValid hPreBLen hPreBExact with ⟨wt, hwt01, hwtSep, hDotEq⟩
                        refine ⟨hSelfNotIn, wt, hwt01, hwtSep, ?_⟩
                        rw [hazEq, ← hValEq, Nat.add_sub_cancel, hDotEq]
                      · simp only [hxb, ↓reduceIte] at hNe0 ⊢
                        exact haccVal x a hNodupX hNe0
            · have hqBadT : Bool.or qAs.isEmpty
                  (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))) = true := by
                cases hEmpB : qAs.isEmpty
                · cases hStrB : isStrictAsc qAs 0
                  · simp
                  · simp only [Bool.false_or, Bool.not_true, Bool.not_eq_true', nat_ble_eq_false]
                    simp only [hEmpB, Bool.false_eq_true, not_false_eq_true, hStrB, true_and] at hqOk
                    omega
                · simp
              rw [hqBadT] at hEq
              simp at hEq
      · have hminT : Bool.not (Nat.ble minB b) = true := by simp; omega
        rw [hminT] at hEq
        simp at hEq

theorem evalAllBu64_sound {tUnpack tLoop : BLoop} {sepLByA : BST (BST ℕ)}
    {avBST powBBST sepRPacked : BST ℕ} {wPolyBST preLBST : BST (List ℕ)}
    {Xprev X Z nCols nChunks : ℕ} {wTot : List ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)} {buGroups : List (ℕ × ℕ)} {zByBBST : BST (BST ℕ)}
    (hX2 : 2 ≤ X)
    (hXprev : Xprev = X ^ 63)
    (hZ : Z = X ^ 64 * X ^ 64)
    (hChunks : nChunks = (nCols + 63) / 64)
    (hnChunks : 0 < nChunks)
    (hTriplesCol : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X)
    (hwLen : wTot.length = nChunks)
    (hwGet : ∀ c < nChunks, wTot.getD c 0 =
      evalBase X ((List.range 64).map (wCoeffAll allTriples powBBST c)))
    (hwPoly : ∀ b1,
      (wPolyBST.getD [] b1 = [] ∧ allTriples.filter (fun t => decide (t.1 = b1)) = []) ∨
      ((wPolyBST.getD [] b1).length = nChunks ∧
        ∀ c < nChunks, (wPolyBST.getD [] b1).getD c 0 =
          evalBase X ((List.range 64).map
            (wCoeffAll (allTriples.filter (fun t => decide (t.1 = b1))) powBBST c))))
    (hPreL : ∀ a, preLBST.getD [] a = [] ∨
      SubLRowValid sepLByA avBST X nChunks a (preLBST.getD [] a))
    (hbuLen : buGroups.length ≤ 16383)
    (hEq : evalAllBu64 tUnpack tLoop Xprev X Z wTot wPolyBST sepRPacked preLBST
      buGroups 0 [] = some zByBBST) :
    ∀ b a, (decodeU16 (sepRPacked.getD 0 b)).Nodup →
      (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      ZEntryValid sepLByA avBST powBBST sepRPacked allTriples a b
        ((zByBBST.getD .empty b).getD 0 a) :=
  evalAllBu64_sound_aux hX2 hXprev hZ hChunks hnChunks hTriplesCol hSumLtX hwLen hwGet hwPoly hPreL
    buGroups 0 [] zByBBST (by simpa using hbuLen) List.Pairwise.nil (fun _ hp => nomatch hp)
    (fun _ _ _ hNe0 => absurd rfl hNe0) hEq

/-! ## `numberList`, `verifyUStep`, `checkProductTile`, and `checkTileListCovers` Soundness -/

theorem sepBit_irrefl (sepByA : BST (BST ℕ)) (x : ℕ) : sepBit sepByA x x = false := by
  unfold sepBit; simp

theorem numberList_spec :
    ∀ (xs : List ℕ) (i : ℕ) (acc : List (ℕ × ℕ)),
      numberList xs i acc = acc.reverse ++ (List.range xs.length).map (fun k => (i + k, xs.getD k 65537))
  | [], _, acc => by simp [numberList, revList_eq]
  | x :: rxs, i, acc => by
      rw [numberList_cons, forceNat_eq, nat_add_eq, numberList_spec rxs (i + 1) ((i, x) :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.getD_cons_zero, List.map_map]
      congr 2
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_def, List.getD_cons_succ]
      congr 1
      omega

theorem numberList_bst_getD {xs : List ℕ} (hLen : xs.length ≤ 16383) (k : ℕ) :
    (BST.ofSorted (numberList xs 0 [])).getD 65537 k = xs.getD k 65537 := by
  have hNum : numberList xs 0 [] = (List.range xs.length).map (fun j => (j, xs.getD j 65537)) := by
    simpa using numberList_spec xs 0 []
  rw [hNum]
  have hSort : ((List.range xs.length).map (fun j => (j, xs.getD j 65537))).Pairwise
      (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]; exact List.pairwise_lt_range
  have hLen' : ((List.range xs.length).map (fun j => (j, xs.getD j 65537))).length ≤ 16383 := by
    simpa using hLen
  rw [BST.getD_ofSorted _ hSort hLen']
  by_cases hk : k < xs.length
  · apply assocGetD_eq_of_mem hSort
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  · rw [assocGetD_eq_default_of_forall_ne]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    · intro p hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hj
      omega

private theorem sum_range_filter_j (vCnt : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)),
      (∀ t ∈ ts, t.2.2 < vCnt) →
      ((List.range vCnt).map (fun j =>
        (ts.filter (fun t => decide (t.2.2 = j))).length)).sum = ts.length
  | [], _ => by simp
  | t :: tl, hlt => by
      have htLt : t.2.2 < vCnt := hlt t List.mem_cons_self
      have htlLt : ∀ x ∈ tl, x.2.2 < vCnt := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hStep : (List.range vCnt).map (fun j =>
          ((t :: tl).filter (fun x => decide (x.2.2 = j))).length) =
          (List.range vCnt).map (fun j =>
            (if j = t.2.2 then 1 else 0) +
              (tl.filter (fun x => decide (x.2.2 = j))).length) := by
        apply List.map_congr_left
        intro j _
        rw [List.filter_cons]
        by_cases hj : j = t.2.2
        · subst hj; simp [Nat.add_comm]
        · have hne : t.2.2 ≠ j := Ne.symm hj
          simp [hj, hne]
      rw [hStep, list_sum_map_add, list_sum_range_ite (fun _ => 1) t.2.2 vCnt,
        sum_range_filter_j vCnt tl htlLt]
      simp [htLt, Nat.add_comm]

private theorem allTriples_surj_and_card {nCols vCnt vLo : ℕ}
    {avBST rowsPacked : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    {allTriples : List (ℕ × ℕ × ℕ)}
    (hTriplesPair : allTriples.Pairwise
      (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)))
    (hTriplesMem : ∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
      memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true)
    (havInj : ∀ k1 < nCols, ∀ k2 < nCols,
      avBST.getD 65537 k1 = avBST.getD 65537 k2 → k1 = k2)
    (hvRowsGet : ∀ j < vCnt, vRowsBST.getD [] j = unpackPairsFO (rowsPacked.getD 0 (vLo + j)))
    (hvRowsStrict : ∀ j < vCnt, isStrictPairs (unpackPairsFO (rowsPacked.getD 0 (vLo + j))) = true)
    (hTriplesLen : allTriples.length =
      ((List.range vCnt).map (fun j => (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length)).sum) :
    ∀ j < vCnt,
      (allTriples.filter (fun t => decide (t.2.2 = j))).length =
        (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ∧
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j)),
        ∃ t ∈ allTriples, t.2.2 = j ∧ avBST.getD 65537 t.2.1 = p.1 ∧ t.1 = p.2 := by
  have hAllNodup : allTriples.Nodup := by
    rw [List.Nodup]
    exact hTriplesPair.imp (fun {x y} hxy hEq => by
      subst hEq
      rcases hxy with h | ⟨_, h⟩ <;> omega)
  let proj (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (avBST.getD 65537 t.2.1, t.1)
  have hSubAndNodup : ∀ j < vCnt,
      let Tj := allTriples.filter (fun t => decide (t.2.2 = j))
      let Rj := unpackPairsFO (rowsPacked.getD 0 (vLo + j))
      (Tj.map proj).Nodup ∧ Rj.Nodup ∧ (Tj.map proj).toFinset ⊆ Rj.toFinset ∧
        Tj.length ≤ Rj.length := by
    intro j hj
    let Tj := allTriples.filter (fun t => decide (t.2.2 = j))
    let Rj := unpackPairsFO (rowsPacked.getD 0 (vLo + j))
    have hTjNodup : Tj.Nodup := hAllNodup.filter _
    have hMapNodup : (Tj.map proj).Nodup := by
      refine hTjNodup.map_on ?_
      intro t1 ht1 t2 ht2 hEq
      simp only [proj, Prod.mk.injEq] at hEq
      have hj1 : t1.2.2 = j := by simpa using (List.mem_filter.mp ht1).2
      have hj2 : t2.2.2 = j := by simpa using (List.mem_filter.mp ht2).2
      have hk1 : t1.2.1 < nCols := (hTriplesMem t1 (List.mem_of_mem_filter ht1)).1
      have hk2 : t2.2.1 < nCols := (hTriplesMem t2 (List.mem_of_mem_filter ht2)).1
      have hkEq : t1.2.1 = t2.2.1 := havInj t1.2.1 hk1 t2.2.1 hk2 hEq.1
      rcases t1 with ⟨b1, k1, j1⟩
      rcases t2 with ⟨b2, k2, j2⟩
      dsimp only at hkEq hj1 hj2 hEq
      subst hkEq; subst hj1; subst hj2
      rw [hEq.2]
    have hRjNodup : Rj.Nodup := isStrictPairs_nodup (hvRowsStrict j hj)
    have hSub : (Tj.map proj).toFinset ⊆ Rj.toFinset := by
      intro p hp
      rw [List.mem_toFinset] at hp ⊢
      rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
      have hjT : t.2.2 = j := by simpa using (List.mem_filter.mp ht).2
      have hmp := (hTriplesMem t (List.mem_of_mem_filter ht)).2.2
      rw [hjT, hvRowsGet j hj] at hmp
      exact memPair_sound hmp
    have hCardLe : Tj.length ≤ Rj.length := by
      have hc1 : (Tj.map proj).toFinset.card = Tj.length := by
        rw [List.toFinset_card_of_nodup hMapNodup, List.length_map]
      have hc2 : Rj.toFinset.card = Rj.length := List.toFinset_card_of_nodup hRjNodup
      rw [← hc1, ← hc2]
      exact Finset.card_le_card hSub
    exact ⟨hMapNodup, hRjNodup, hSub, hCardLe⟩
  have hAllEqLen : ∀ j ∈ List.range vCnt,
      (allTriples.filter (fun t => decide (t.2.2 = j))).length =
        (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length := by
    refine list_forall_eq_of_le_of_sum_eq
      (fun j => (allTriples.filter (fun t => decide (t.2.2 = j))).length)
      (fun j => (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length)
      (fun j hj => (hSubAndNodup j (List.mem_range.mp hj)).2.2.2) ?_
    rw [sum_range_filter_j vCnt allTriples (fun t ht => (hTriplesMem t ht).2.1), hTriplesLen]
  intro j hj
  have hLenJ : (allTriples.filter (fun t => decide (t.2.2 = j))).length =
      (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length :=
    hAllEqLen j (List.mem_range.mpr hj)
  refine ⟨hLenJ, fun p hp => ?_⟩
  rcases hSubAndNodup j hj with ⟨hMapNodup, hRjNodup, hSub, _⟩
  have hFinEq : ((allTriples.filter (fun t => decide (t.2.2 = j))).map proj).toFinset =
      (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).toFinset := by
    apply Finset.eq_of_subset_of_card_le hSub
    rw [List.toFinset_card_of_nodup hMapNodup, List.length_map,
        List.toFinset_card_of_nodup hRjNodup, hLenJ]
  have hpMem : p ∈ (allTriples.filter (fun t => decide (t.2.2 = j))).map proj := by
    rw [← List.mem_toFinset, hFinEq, List.mem_toFinset]
    exact hp
  rcases List.mem_map.mp hpMem with ⟨t, ht, hpEq⟩
  rcases List.mem_filter.mp ht with ⟨htAll, htj⟩
  have htj' : t.2.2 = j := by simpa using htj
  rcases p with ⟨pa, pb⟩
  simp only [proj, Prod.mk.injEq] at hpEq
  exact ⟨t, htAll, htj', hpEq.1, hpEq.2⟩

private theorem checkSliceMaskLanes_sound (Yu uIdx vLo B : ℕ) (powBBST : BST ℕ) :
    ∀ (fuel j remMask : ℕ),
      checkSliceMaskLanes fuel Yu uIdx vLo B powBBST j remMask = true →
      ∀ d < fuel, uIdx < vLo + (j + d) → Nat.testBit remMask d = true →
        (Yu / powBBST.getD 0 (j + d)) % B = 0
  | 0, _, _, _, _, hd, _, _ => nomatch hd
  | fuel + 1, j, remMask, h, d, hd, huLt, hBit => by
      rw [checkSliceMaskLanes_succ] at h
      simp only [bcond_eq_ite, forceNat_eq, nat_mod_eq, nat_div_eq, nat_add_eq] at h
      cases hRem0 : Nat.beq remMask 0
      · rw [hRem0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases d with
        | zero =>
            rw [Nat.add_zero] at huLt ⊢
            rw [Nat.testBit_zero] at hBit
            have hMod1 : remMask % 2 = 1 := of_decide_eq_true hBit
            have hSkipF : Bool.or (Nat.beq (remMask % 2) 0) (Nat.ble (vLo + j) uIdx) = false := by
              rw [hMod1]
              simp only [Bool.or_eq_false_iff, nat_beq_eq_false, nat_ble_eq_false]
              exact ⟨by decide, huLt⟩
            rw [hSkipF] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hLane : Nat.beq ((Yu / powBBST.getD 0 j) % B) 0
            · rw [hLane] at h; simp at h
            · exact Nat.eq_of_beq_eq_true hLane
        | succ d' =>
            rw [Nat.testBit_succ] at hBit
            have hNext : checkSliceMaskLanes fuel Yu uIdx vLo B powBBST (j + 1) (remMask / 2) = true := by
              cases hSkip : Bool.or (Nat.beq (remMask % 2) 0) (Nat.ble (vLo + j) uIdx)
              · rw [hSkip] at h
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                cases hLane : Nat.beq ((Yu / powBBST.getD 0 j) % B) 0
                · rw [hLane] at h; simp at h
                · rw [hLane] at h; simpa using h
              · rw [hSkip] at h; simpa using h
            have hIdxEq : j + 1 + d' = j + (d' + 1) := by omega
            have huLt' : uIdx < vLo + (j + 1 + d') := by rw [hIdxEq]; exact huLt
            have hRes := checkSliceMaskLanes_sound Yu uIdx vLo B powBBST fuel (j + 1) (remMask / 2)
              hNext d' (Nat.lt_of_succ_lt_succ hd) huLt' hBit
            rwa [hIdxEq] at hRes
      · have hr0 : remMask = 0 := Nat.eq_of_beq_eq_true hRem0
        subst hr0
        simp at hBit

private theorem sliceMask_testBit_eq {bandMask vLo vHi v : ℕ}
    (hSameBand : vLo / 256 = (vHi - 1) / 256)
    (hvLo : vLo ≤ v) (hvHi : v < vHi) :
    Nat.testBit ((bandMask / 2 ^ (vLo % 256)) % 2 ^ (vHi - vLo)) (v - vLo) =
      Nat.testBit bandMask (v % 256) := by
  have hjLt : v - vLo < vHi - vLo := by omega
  rw [Nat.testBit_mod_two_pow]
  simp only [hjLt, decide_true, Bool.true_and]
  rw [Nat.testBit_div_two_pow]
  have hvBand : v / 256 = vLo / 256 := by
    have h1 : vLo / 256 ≤ v / 256 := Nat.div_le_div_right hvLo
    have h2 : v / 256 ≤ (vHi - 1) / 256 := Nat.div_le_div_right (by omega)
    omega
  have hModEq : v - vLo + vLo % 256 = v % 256 := by
    have hD1 := Nat.div_add_mod v 256
    have hD2 := Nat.div_add_mod vLo 256
    rw [hvBand] at hD1
    omega
  rw [hModEq]

private theorem sumRowZ_spec (zByBBST : BST (BST ℕ)) :
    ∀ (row : List (ℕ × ℕ)) (acc Yu : ℕ),
      sumRowZ zByBBST row acc = some Yu →
      (∀ p ∈ row, (zByBBST.getD .empty p.2).getD 0 p.1 ≠ 0) ∧
      Yu = acc + (row.map (fun p => (zByBBST.getD .empty p.2).getD 0 p.1 - 1)).sum
  | [], acc, Yu, h => by
      simp only [sumRowZ, Option.some.injEq] at h
      subst h
      exact ⟨(fun _ hp => nomatch hp), by simp⟩
  | (a, b) :: rest, acc, Yu, h => by
      rw [sumRowZ_cons] at h
      dsimp only at h
      cases h0 : Nat.beq ((zByBBST.getD .empty b).getD 0 a) 0
      · rw [h0] at h
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, forceNat_eq, nat_add_eq, nat_sub_eq] at h
        rcases sumRowZ_spec zByBBST rest
          (acc + ((zByBBST.getD .empty b).getD 0 a - 1)) Yu h with ⟨hRestNe, hYuEq⟩
        have hHeadNe : (zByBBST.getD .empty b).getD 0 a ≠ 0 := by
          simpa [nat_beq_eq_false] using h0
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | htl
          · exact hHeadNe
          · exact hRestNe p htl
        · simp only [List.map_cons, List.sum_cons]
          omega
      · rw [h0] at h; simp at h

private theorem triple_sum_eq_evalBase (B vCnt : ℕ) (powBBST : BST ℕ)
    (hPowB : ∀ j < vCnt, powBBST.getD 0 j = B ^ j) (wt : (ℕ × ℕ × ℕ) → ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)), (∀ t ∈ ts, t.2.2 < vCnt) →
      (ts.map (fun t => wt t * powBBST.getD 0 t.2.2)).sum =
        evalBase B ((List.range vCnt).map (fun j =>
          ((ts.filter (fun t => decide (t.2.2 = j))).map wt).sum))
  | [], _ => by
      have h0 : (List.range vCnt).map
          (fun j => (([].filter (fun t : ℕ × ℕ × ℕ => decide (t.2.2 = j))).map wt).sum) =
          List.replicate vCnt 0 := by
        apply List.ext_getElem
        · simp
        · intro i _ _; simp
      rw [h0, evalBase_replicate_zero]
      rfl
  | t :: tl, hlt => by
      have htLt : t.2.2 < vCnt := hlt t List.mem_cons_self
      have htlLt : ∀ x ∈ tl, x.2.2 < vCnt := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hDelta : wt t * B ^ t.2.2 =
          evalBase B ((List.range vCnt).map (fun j => if j = t.2.2 then wt t else 0)) := by
        rw [evalBase_map_range_delta B t.2.2 (wt t) vCnt,
          ite_eq_left_iff.mpr (fun h => absurd htLt h)]
      simp only [List.map_cons, List.sum_cons]
      rw [hPowB t.2.2 htLt, hDelta,
        triple_sum_eq_evalBase B vCnt powBBST hPowB wt tl htlLt,
        ← evalBase_map_range_add]
      congr 1
      apply List.map_congr_left
      intro j _
      rw [List.filter_cons]
      by_cases hj : j = t.2.2
      · subst hj; simp
      · have hne : t.2.2 ≠ j := Ne.symm hj
        simp [hj, hne]

private theorem row_sum_evalBase (B vCnt : ℕ) (F : (ℕ × ℕ) → ℕ → ℕ) :
    ∀ (row : List (ℕ × ℕ)),
      (row.map (fun p => evalBase B ((List.range vCnt).map (F p)))).sum =
        evalBase B ((List.range vCnt).map (fun j => (row.map (fun p => F p j)).sum))
  | [] => by
      have h0 : (List.range vCnt).map (fun j => ([].map (fun p : ℕ × ℕ => F p j)).sum) =
          List.replicate vCnt 0 := by
        apply List.ext_getElem
        · simp
        · intro i _ _; simp
      rw [h0, evalBase_replicate_zero]
      rfl
  | p :: rps => by
      simp only [List.map_cons, List.sum_cons]
      rw [row_sum_evalBase B vCnt F rps, ← evalBase_map_range_add]

private theorem filter_wt_le_One_sum_le {α : Type} (wt : α → ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, wt x ≤ 1) → (xs.map wt).sum ≤ xs.length
  | [], _ => le_refl 0
  | x :: rxs, hle => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := hle x List.mem_cons_self
      have ih := filter_wt_le_One_sum_le wt rxs (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      omega

private theorem nodup_sum_eq_one_other_zero {α : Type} {xs : List α} {wt : α → ℕ} {x0 : α}
    (hNodup : xs.Nodup) (hx0Mem : x0 ∈ xs) (hx0Val : wt x0 = 1)
    (hSum1 : (xs.map wt).sum = 1) :
    ∀ y ∈ xs, y ≠ x0 → wt y = 0 := by
  induction xs with
  | nil => nomatch hx0Mem
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hhdNotMem, htlNodup⟩
      simp only [List.map_cons, List.sum_cons] at hSum1
      intro y hy hyNe
      rcases List.mem_cons.mp hx0Mem with rfl | hx0Tl
      · rw [hx0Val] at hSum1
        have htlSum0 : (tl.map wt).sum = 0 := by omega
        rcases List.mem_cons.mp hy with rfl | hyTl
        · exact absurd rfl hyNe
        · have hle := list_mem_le_sum (List.mem_map_of_mem hyTl (f := wt))
          omega
      · have hwt1Le : 1 ≤ (tl.map wt).sum := by
          have hle := list_mem_le_sum (List.mem_map_of_mem hx0Tl (f := wt))
          omega
        have hhd0 : wt hd = 0 := by omega
        have htl1 : (tl.map wt).sum = 1 := by omega
        rcases List.mem_cons.mp hy with rfl | hyTl
        · exact hhd0
        · exact ih htlNodup hx0Tl htl1 y hyTl hyNe

def TilePairChecks (sepLByA sepRByA : BST (BST ℕ)) (rowsPacked : BST ℕ)
    (sepGByA : BST (BST ℕ)) (uLo uEnd vLo vHi : ℕ) : Prop :=
  ∀ u, uLo ≤ u → u < uEnd →
    (∀ v, vLo ≤ v → v < vHi → u < v → sepBit sepGByA u v = true →
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
        sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) ∧
    (vLo ≤ u → u < vHi →
      ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u),
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 u),
        p ≠ q → sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true)

private def VerifyUInv (sepLByA sepRByA : BST (BST ℕ)) (rowsPacked : BST ℕ)
    (sepGByA : BST (BST ℕ)) (uLo uEnd vLo vHi : ℕ) : VerifyUState → Prop
  | .fail => True
  | .ok => TilePairChecks sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi
  | .cont uIdx =>
      uLo ≤ uIdx ∧
      TilePairChecks sepLByA sepRByA rowsPacked sepGByA uLo (min uEnd uIdx) vLo vHi

private theorem verifyUStep_inv {sepLByA sepRByA sepGByA zByBBST : BST (BST ℕ)}
    {avBST sepRPacked rowsPacked powBBST : BST ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)}
    {nL nR nG uLo uEnd vLo vHi vCnt vBand vShift vMaskMod B maxVRowLen : ℕ}
    (hvCnt : vCnt = vHi - vLo)
    (hvBand : vBand = vLo / 256)
    (hvShift : vShift = 2 ^ (vLo % 256))
    (hvMaskMod : vMaskMod = 2 ^ vCnt)
    (hSameBand : vLo / 256 = (vHi - 1) / 256)
    (huEndLeVHi : uEnd ≤ vHi)
    (huEndLe : uEnd ≤ nG)
    (hB : 0 < B)
    (hPowB : ∀ j < vCnt, powBBST.getD 0 j = B ^ j)
    (hAllNodup : allTriples.Nodup)
    (hTriplesJ : ∀ t ∈ allTriples, t.2.2 < vCnt)
    (hMaxV : ∀ j < vCnt, (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ≤ maxVRowLen)
    (hSurjAndCard : ∀ j < vCnt,
      (allTriples.filter (fun t => decide (t.2.2 = j))).length =
        (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ∧
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j)),
        ∃ t ∈ allTriples, t.2.2 = j ∧ avBST.getD 65537 t.2.1 = q.1 ∧ t.1 = q.2)
    (hSepR : ∀ b < nR,
      (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
      ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true)
    (hRowsBound : ∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR)
    (hZValid : ∀ b a, (decodeU16 (sepRPacked.getD 0 b)).Nodup →
      (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      ZEntryValid sepLByA avBST powBBST sepRPacked allTriples a b
        ((zByBBST.getD .empty b).getD 0 a))
    (st : VerifyUState)
    (hst : VerifyUInv sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi st) :
    VerifyUInv sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi
      (verifyUStep uEnd vLo vHi vCnt vBand vShift vMaskMod B maxVRowLen
        rowsPacked sepGByA powBBST zByBBST st) := by
  cases st with
  | ok => exact hst
  | fail => exact trivial
  | cont uIdx =>
      rcases hst with ⟨huLoLe, hPrev⟩
      unfold verifyUStep
      simp only [bcond_eq_ite, forceNat_eq]
      by_cases hDone : uEnd ≤ uIdx
      · rw [Nat.ble_eq.mpr hDone]
        simp only [↓reduceIte, VerifyUInv]
        have hMinEq : min uEnd uIdx = uEnd := Nat.min_eq_left hDone
        rwa [hMinEq] at hPrev
      · have hDoneF : Nat.ble uEnd uIdx = false := by simp; omega
        rw [hDoneF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have huLtEnd : uIdx < uEnd := by omega
        have huLtNG : uIdx < nG := by omega
        set bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
        set sliceMask := Nat.mod (Nat.div bandMask vShift) vMaskMod
        have hSliceBit : ∀ v, vLo ≤ v → v < vHi → sepBit sepGByA uIdx v = true →
            Nat.testBit sliceMask (v - vLo) = true := by
          intro v hvLo hvHi hSepG
          unfold sepBit at hSepG
          simp only [Bool.and_eq_true, nat_div_eq, nat_mod_eq] at hSepG
          have hvBandEq : v / 256 = vBand := by
            have h1 : vLo / 256 ≤ v / 256 := Nat.div_le_div_right hvLo
            have h2 : v / 256 ≤ (vHi - 1) / 256 := Nat.div_le_div_right (by omega)
            omega
          dsimp only [sliceMask, bandMask]
          rw [nat_mod_eq, nat_div_eq, hvShift, hvMaskMod, hvCnt,
              sliceMask_testBit_eq hSameBand hvLo hvHi, ← hvBandEq]
          exact hSepG.2
        set isDiag := Bool.and (Nat.ble vLo uIdx) (Nat.ble (Nat.add uIdx 1) vHi)
        cases hSkip : Bool.and (Bool.not isDiag) (Nat.beq sliceMask 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set row := unpackPairsFO (rowsPacked.getD 0 uIdx)
          set rowLen := lenList row 0
          cases hRowGuard : Bool.or (Bool.not (isStrictPairs row))
              (Bool.not (Nat.ble (Nat.add (Nat.mul rowLen maxVRowLen) 1) B))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
              nat_add_eq, nat_mul_eq] at hRowGuard
            rcases hRowGuard with ⟨hRowStrict, hNoOverflow⟩
            have hRowLenEq : rowLen = row.length := by
              dsimp only [rowLen]; rw [lenList_eq, Nat.add_zero]
            cases hSum : sumRowZ zByBBST row 0 with
            | none => exact trivial
            | some Yu =>
                dsimp only
                rcases sumRowZ_spec zByBBST row 0 Yu hSum with ⟨hRowZNe, hYuSum⟩
                rw [Nat.zero_add] at hYuSum
                cases hFinal : Bool.and
                    (if isDiag = true then
                      Nat.beq (Nat.mod (Nat.div Yu (powBBST.getD 0 (Nat.sub uIdx vLo))) B) rowLen
                     else true)
                    (checkSliceMaskLanes vCnt Yu uIdx vLo B powBBST 0 sliceMask)
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact trivial
                · simp only [↓reduceIte, VerifyUInv, nat_add_eq]
                  simp only [Bool.and_eq_true] at hFinal
                  rcases hFinal with ⟨hDiagOk, hSepOk⟩
                  have hLanes0 := checkSliceMaskLanes_sound Yu uIdx vLo B powBBST vCnt 0 sliceMask hSepOk
                  classical
                  have hPValid : ∀ p ∈ row,
                      ZEntryValid sepLByA avBST powBBST sepRPacked allTriples p.1 p.2
                        ((zByBBST.getD .empty p.2).getD 0 p.1) := by
                    intro p hp
                    have hbLt : p.2 < nR := (hRowsBound uIdx huLtNG p hp).2
                    exact hZValid p.2 p.1 (hSepR p.2 hbLt).1 (hRowZNe p hp)
                  let wtOf (p : ℕ × ℕ) : (ℕ × ℕ × ℕ) → ℕ :=
                    if hp : p ∈ row then Classical.choose (hPValid p hp).2
                    else fun _ => 0
                  have hWtSpec : ∀ p (hp : p ∈ row),
                      (∀ t ∈ allTriples, wtOf p t ≤ 1) ∧
                      (∀ t ∈ allTriples, wtOf p t = 0 →
                        sepBit sepLByA p.1 (avBST.getD 65537 t.2.1) = true ∨
                        t.1 ∈ decodeU16 (sepRPacked.getD 0 p.2)) ∧
                      (zByBBST.getD .empty p.2).getD 0 p.1 - 1 =
                        (allTriples.map (fun t => wtOf p t * powBBST.getD 0 t.2.2)).sum := by
                    intro p hp
                    have hEqWt : wtOf p = Classical.choose (hPValid p hp).2 := by
                      simp only [wtOf, hp, ↓reduceDIte]
                    rw [hEqWt]
                    exact Classical.choose_spec (hPValid p hp).2
                  let F (p : ℕ × ℕ) (j : ℕ) : ℕ :=
                    ((allTriples.filter (fun t => decide (t.2.2 = j))).map (wtOf p)).sum
                  let C (j : ℕ) : ℕ := (row.map (fun p => F p j)).sum
                  have hYuBase : Yu = evalBase B ((List.range vCnt).map C) := by
                    rw [hYuSum, ← row_sum_evalBase B vCnt F row]
                    congr 1
                    apply List.map_congr_left
                    intro p hp
                    rw [(hWtSpec p hp).2.2]
                    exact triple_sum_eq_evalBase B vCnt powBBST hPowB (wtOf p) allTriples hTriplesJ
                  have hCLtB : ∀ x ∈ (List.range vCnt).map C, x < B := by
                    intro x hx
                    rcases List.mem_map.mp hx with ⟨j, hjMem, rfl⟩
                    have hj : j < vCnt := List.mem_range.mp hjMem
                    have hEachLe : ∀ p ∈ row, F p j ≤ maxVRowLen := by
                      intro p hp
                      calc F p j ≤ (allTriples.filter (fun t => decide (t.2.2 = j))).length :=
                            filter_wt_le_One_sum_le (wtOf p) _
                              (fun t ht => (hWtSpec p hp).1 t (List.mem_of_mem_filter ht))
                        _ = (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length :=
                            (hSurjAndCard j hj).1
                        _ ≤ maxVRowLen := hMaxV j hj
                    have hSumLe : C j ≤ (row.map (fun _ => maxVRowLen)).sum :=
                      list_sum_map_le (fun p => F p j) (fun _ => maxVRowLen) hEachLe
                    have hConstSum : (row.map (fun _ => maxVRowLen)).sum = row.length * maxVRowLen := by
                      simp
                    rw [hRowLenEq] at hNoOverflow
                    omega
                  have hLaneExact : ∀ j < vCnt, (Yu / powBBST.getD 0 j) % B = C j := by
                    intro j hj
                    rw [hPowB j hj, hYuBase, evalBase_div_pow_mod hB _ j hCLtB]
                    have hjL : j < ((List.range vCnt).map C).length := by simp [hj]
                    rw [list_getD_eq_getElem _ 0 hjL]
                    simp
                  refine ⟨by omega, fun u hu1 hu2 => ?_⟩
                  have huCases : u < min uEnd uIdx ∨ uIdx = u := by omega
                  rcases huCases with huOld | huEq
                  · exact hPrev u hu1 huOld
                  · subst huEq
                    refine ⟨?_, ?_⟩
                    · intro v hvLo hvHi huv hSepG p hp q hq
                      have hpRow : p ∈ row := hp
                      have hj : v - vLo < vCnt := by omega
                      have hvEq : vLo + (v - vLo) = v := by omega
                      have hC0 : C (v - vLo) = 0 := by
                        rw [← hLaneExact (v - vLo) hj]
                        have hZeroAdd : 0 + (v - vLo) = v - vLo := Nat.zero_add _
                        have hRes := hLanes0 (v - vLo) hj (by omega) (hSliceBit v hvLo hvHi hSepG)
                        rwa [hZeroAdd] at hRes
                      rcases (hSurjAndCard (v - vLo) hj).2 q (by rwa [hvEq]) with
                        ⟨t, htAll, htj, htA, htB⟩
                      have hFp0 : F p (v - vLo) = 0 := by
                        have hle := list_mem_le_sum (List.mem_map_of_mem hpRow (f := fun x => F x (v - vLo)))
                        dsimp only [C] at hC0
                        omega
                      have htInFilt : t ∈ allTriples.filter (fun x => decide (x.2.2 = v - vLo)) :=
                        List.mem_filter.mpr ⟨htAll, by simp [htj]⟩
                      have hwt0 : wtOf p t = 0 := by
                        have hle := list_mem_le_sum (List.mem_map_of_mem htInFilt (f := wtOf p))
                        dsimp only [F] at hFp0
                        omega
                      rcases (hWtSpec p hpRow).2.1 t htAll hwt0 with hSepL | hInSepR
                      · rw [htA] at hSepL; exact Or.inl hSepL
                      · have hbLt : p.2 < nR := (hRowsBound uIdx huLtNG p hpRow).2
                        have hSepRB := ((hSepR p.2 hbLt).2 t.1 hInSepR).2
                        rw [htB] at hSepRB; exact Or.inr hSepRB
                    · intro huVLo huVHi p hp q hq hpqNe
                      have hpRow : p ∈ row := hp
                      have hqRow : q ∈ row := hq
                      have hIsDiagT : isDiag = true := by
                        dsimp only [isDiag]
                        simp [Bool.and_eq_true]
                        omega
                      rw [hIsDiagT] at hDiagOk
                      simp only [↓reduceIte, nat_beq_eq_true, nat_mod_eq, nat_div_eq,
                        nat_sub_eq] at hDiagOk
                      let j0 := uIdx - vLo
                      have hj0 : j0 < vCnt := by omega
                      have huEq : vLo + j0 = uIdx := by omega
                      have hCj0 : C j0 = row.length := by
                        rw [← hRowLenEq, ← hDiagOk, hLaneExact j0 hj0]
                      have hSelfTriple : ∀ r ∈ row,
                          ∃ tr ∈ allTriples.filter (fun x => decide (x.2.2 = j0)),
                            avBST.getD 65537 tr.2.1 = r.1 ∧ tr.1 = r.2 ∧ wtOf r tr = 1 := by
                        intro r hr
                        have hrUnp : r ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j0)) := by
                          rw [huEq]; exact hr
                        rcases (hSurjAndCard j0 hj0).2 r hrUnp with
                          ⟨tr, htrAll, htrj, htrA, htrB⟩
                        have htrFilt : tr ∈ allTriples.filter (fun x => decide (x.2.2 = j0)) :=
                          List.mem_filter.mpr ⟨htrAll, by simp [htrj]⟩
                        have htrLe1 : wtOf r tr ≤ 1 := (hWtSpec r hr).1 tr htrAll
                        have htrNe0 : wtOf r tr ≠ 0 := by
                          intro h0
                          rcases (hWtSpec r hr).2.1 tr htrAll h0 with hSL | hSR
                          · rw [htrA, sepBit_irrefl] at hSL; simp at hSL
                          · rw [htrB] at hSR
                            exact (hPValid r hr).1 hSR
                        exact ⟨tr, htrFilt, htrA, htrB, by omega⟩
                      have hFGe1 : ∀ r ∈ row, 1 ≤ F r j0 := by
                        intro r hr
                        rcases hSelfTriple r hr with ⟨tr, htrFilt, _, _, htr1⟩
                        have hle := list_mem_le_sum (List.mem_map_of_mem htrFilt (f := wtOf r))
                        dsimp only [F]
                        omega
                      have hFEq1 : ∀ r ∈ row, 1 = F r j0 := by
                        refine list_forall_eq_of_le_of_sum_eq (fun _ => 1) (fun r => F r j0) hFGe1 ?_
                        have hOnesSum : (row.map (fun _ => 1)).sum = row.length := by simp
                        rw [hOnesSum]
                        exact hCj0.symm
                      rcases hSelfTriple p hpRow with ⟨tp, htpFilt, htpA, htpB, htp1⟩
                      have hqUnp : q ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j0)) := by
                        rw [huEq]; exact hqRow
                      rcases (hSurjAndCard j0 hj0).2 q hqUnp with
                        ⟨tq, htqAll, htqj, htqA, htqB⟩
                      have htqFilt : tq ∈ allTriples.filter (fun x => decide (x.2.2 = j0)) :=
                        List.mem_filter.mpr ⟨htqAll, by simp [htqj]⟩
                      have htqNeTp : tq ≠ tp := by
                        intro hEqT
                        apply hpqNe
                        apply Prod.ext
                        · rw [← htpA, ← htqA, hEqT]
                        · rw [← htpB, ← htqB, hEqT]
                      have hwtq0 : wtOf p tq = 0 :=
                        nodup_sum_eq_one_other_zero (hAllNodup.filter _) htpFilt htp1
                          (hFEq1 p hpRow).symm tq htqFilt htqNeTp
                      rcases (hWtSpec p hpRow).2.1 tq htqAll hwtq0 with hSepL | hInSepR
                      · rw [htqA] at hSepL; exact Or.inl hSepL
                      · have hbLt : p.2 < nR := (hRowsBound uIdx huLtNG p hpRow).2
                        have hSepRB := ((hSepR p.2 hbLt).2 tq.1 hInSepR).2
                        rw [htqB] at hSepRB; exact Or.inr hSepRB
          · simp only [↓reduceIte]; exact trivial
        · -- Skipped because ¬isDiag ∧ sliceMask = 0
          simp only [↓reduceIte, VerifyUInv, nat_add_eq]
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_true] at hSkip
          rcases hSkip with ⟨hNotDiag, hSlice0⟩
          refine ⟨by omega, fun u hu1 hu2 => ?_⟩
          have huCases : u < min uEnd uIdx ∨ uIdx = u := by omega
          rcases huCases with huOld | huEq
          · exact hPrev u hu1 huOld
          · subst huEq
            refine ⟨?_, ?_⟩
            · intro v hvLo hvHi _ hSepG
              exfalso
              have hBit := hSliceBit v hvLo hvHi hSepG
              rw [hSlice0] at hBit
              simp at hBit
            · intro huVLo huVHi
              exfalso
              have hDiagT : isDiag = true := by
                dsimp only [isDiag]
                simp [Bool.and_eq_true]
                omega
              rw [hDiagT] at hNotDiag
              simp at hNotDiag

theorem verifyUStep_sound {tLoop : BLoop} {sepLByA sepRByA sepGByA zByBBST : BST (BST ℕ)}
    {avBST sepRPacked rowsPacked powBBST : BST ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)}
    {nL nR nG uLo uEnd vLo vHi vCnt vBand vShift vMaskMod B maxVRowLen : ℕ}
    (hvCnt : vCnt = vHi - vLo)
    (hvBand : vBand = vLo / 256)
    (hvShift : vShift = 2 ^ (vLo % 256))
    (hvMaskMod : vMaskMod = 2 ^ vCnt)
    (hSameBand : vLo / 256 = (vHi - 1) / 256)
    (huEndLeVHi : uEnd ≤ vHi)
    (huEndLe : uEnd ≤ nG)
    (hB : 0 < B)
    (hPowB : ∀ j < vCnt, powBBST.getD 0 j = B ^ j)
    (hAllNodup : allTriples.Nodup)
    (hTriplesJ : ∀ t ∈ allTriples, t.2.2 < vCnt)
    (hMaxV : ∀ j < vCnt, (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ≤ maxVRowLen)
    (hSurjAndCard : ∀ j < vCnt,
      (allTriples.filter (fun t => decide (t.2.2 = j))).length =
        (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ∧
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j)),
        ∃ t ∈ allTriples, t.2.2 = j ∧ avBST.getD 65537 t.2.1 = q.1 ∧ t.1 = q.2)
    (hSepR : ∀ b < nR,
      (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
      ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true)
    (hRowsBound : ∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR)
    (hZValid : ∀ b a, (decodeU16 (sepRPacked.getD 0 b)).Nodup →
      (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      ZEntryValid sepLByA avBST powBBST sepRPacked allTriples a b
        ((zByBBST.getD .empty b).getD 0 a))
    (hRun : VerifyUState.isOk
      (iterateBLoop
        (verifyUStep uEnd vLo vHi vCnt vBand vShift vMaskMod B maxVRowLen
          rowsPacked sepGByA powBBST zByBBST)
        tLoop (.cont uLo)) = true) :
    TilePairChecks sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi :=
  iterateBLoop_of_isOk VerifyUState.isOk
    (VerifyUInv sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi)
    tLoop (.cont uLo) hRun
    ⟨le_refl uLo, fun u hu1 hu2 => by omega⟩
    (verifyUStep_inv hvCnt hvBand hvShift hvMaskMod hSameBand huEndLeVHi huEndLe hB hPowB
      hAllNodup hTriplesJ hMaxV hSurjAndCard hSepR hRowsBound hZValid)
    (fun st hInv hOk => by
      cases st with
      | ok => exact hInv
      | fail => simp [VerifyUState.isOk] at hOk
      | cont _ => simp [VerifyUState.isOk] at hOk)

theorem checkProductTileAux_sound {loop8 loop11 loop12 loop13 : BLoop} {p256 : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {sepRPacked rowsPacked : BST ℕ}
    {nL nR nG uLo uCnt vLo V wBits actAvPacked : ℕ}
    {bvGroups auHints buGroups : List (ℕ × ℕ)}
    (hp256 : ∀ off < 256, p256.getD 1 off = 2 ^ off)
    (hSepR : ∀ b < nR,
      (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
      ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true)
    (hRowsBound : ∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR)
    (hOk : checkProductTileAux loop8 loop11 loop12 loop13 p256
      sepLByA sepRPacked rowsPacked sepGByA nG uLo uCnt vLo V wBits actAvPacked
      bvGroups auHints buGroups = true) :
    TilePairChecks sepLByA sepRByA rowsPacked sepGByA
      uLo (min (min nG (vLo + V)) (uLo + uCnt)) vLo (min nG (vLo + V)) := by
  unfold checkProductTileAux at hOk
  simp only [bcond_eq_ite] at hOk
  set vHi := capRangeEnd nG vLo V
  set uEnd := capRangeEnd vHi uLo uCnt
  have hvHiEq : vHi = min nG (vLo + V) := capRangeEnd_eq_min nG vLo V
  have huEndEq : uEnd = min vHi (uLo + uCnt) := capRangeEnd_eq_min vHi uLo uCnt
  rw [← hvHiEq, ← huEndEq]
  cases hEmptyTile : Bool.or (Nat.ble vHi vLo) (Nat.ble uEnd uLo)
  · rw [hEmptyTile] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    simp only [Bool.or_eq_false_iff, nat_ble_eq_false] at hEmptyTile
    rcases hEmptyTile with ⟨hvLoLt, huLoLt⟩
    cases hBadParam : Bool.or (Bool.not (Nat.ble V 64))
        (Bool.or (Nat.beq wBits 0)
          (Bool.not (Nat.beq (Nat.div vLo 256) (Nat.div (Nat.sub vHi 1) 256))))
    · rw [hBadParam] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
        nat_beq_eq_false, nat_beq_eq_true, nat_div_eq, nat_sub_eq] at hBadParam
      rcases hBadParam with ⟨hV64, hwBitsNe0, hSameBand⟩
      simp only [forceNat_eq, seqBST_eq, seqList_eq] at hOk
      set vCnt := Nat.sub vHi vLo
      set vBand := Nat.div vLo 256
      set vShift := p256.getD 1 (Nat.mod vLo 256)
      set vMaskMod := Nat.pow 2 vCnt
      set B := Nat.pow 2 wBits
      set bPowV := Nat.pow B V
      set X := Nat.pow 2 (Nat.add (Nat.mul V wBits) 18)
      set powBBST := buildSmallPowBST V B
      have hvCntDef : vCnt = vHi - vLo := rfl
      have hvBandDef : vBand = vLo / 256 := rfl
      have hvShiftDef : vShift = 2 ^ (vLo % 256) := hp256 (vLo % 256) (Nat.mod_lt vLo (by decide))
      have hvMaskModDef : vMaskMod = 2 ^ vCnt := rfl
      have hBDef : B = 2 ^ wBits := rfl
      have hbPowVDef : bPowV = B ^ V := rfl
      have hXDef : X = 2 ^ (V * wBits + 18) := rfl
      have hBPos : 0 < B := by rw [hBDef]; positivity
      have hvCntLeV : vCnt ≤ V := by omega
      have hPowB : ∀ j < vCnt, powBBST.getD 0 j = B ^ j := by
        intro j hj
        have hjV : j < V := lt_of_lt_of_le hj hvCntLeV
        dsimp only [powBBST]
        rw [buildSmallPowBST_getD V B (by omega) 0 j]
        simp [hjV]
      cases hVR : BuildVRState.toOption
          (iterateBLoop (buildVRStep vCnt vLo rowsPacked) loop8 (.cont 0 0 0 [])) with
      | none => rw [hVR] at hOk; simp at hOk
      | some vrTriple =>
          rcases vrTriple with ⟨vRowsPairs, expectedVTerms, maxVRowLen⟩
          rw [hVR] at hOk
          dsimp only at hOk
          rcases buildVR_sound hVR with
            ⟨_, hvRowsEq, hvRowsStrict, hExpEq, hMaxV⟩
          cases hExp0 : Nat.beq expectedVTerms 0
          · rw [hExp0] at hOk
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            cases hXGuard : Bool.not (Nat.ble (Nat.add (Nat.mul expectedVTerms bPowV) 1) X)
            · rw [hXGuard] at hOk
              simp only [Bool.false_eq_true, ↓reduceIte] at hOk
              simp only [Bool.not_eq_false', nat_ble_eq_true, nat_add_eq, nat_mul_eq] at hXGuard
              cases hAv : unpackU16With loop13 actAvPacked with
              | none => rw [hAv] at hOk; simp at hOk
              | some activeAv =>
                  rw [hAv] at hOk
                  dsimp only at hOk
                  have hAvDec : activeAv = decodeU16 actAvPacked := unpackU16With_eq_some hAv
                  set nCols := lenList activeAv 0
                  have hnColsEq : nCols = activeAv.length := by
                    dsimp only [nCols]; rw [lenList_eq, Nat.add_zero]
                  cases hAvBad : Bool.or (Nat.beq nCols 0)
                      (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0)))
                  · rw [hAvBad] at hOk
                    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_beq_eq_false,
                      nat_ble_eq_true] at hAvBad
                    rcases hAvBad with ⟨hnColsNe0, hnCols8191, hAvStrict⟩
                    set nChunks := Nat.div (Nat.add nCols 63) 64
                    have hnChunksDef : nChunks = (nCols + 63) / 64 := rfl
                    have hnChunksPos : 0 < nChunks := by omega
                    set avBST := BST.ofSorted (numberList activeAv 0 [])
                    set powX64BST := buildSmallPowBST 65 X
                    set vRowsBST := BST.ofSorted vRowsPairs
                    set initWTot := repVal nChunks 0
                    have hPowX : ∀ i < 65, powX64BST.getD 0 i = X ^ i := by
                      intro i hi
                      dsimp only [powX64BST]
                      rw [buildSmallPowBST_getD 65 X (by decide) 0 i]
                      simp [hi]
                    have havGet : ∀ k, avBST.getD 65537 k = activeAv.getD k 65537 := by
                      intro k
                      exact numberList_bst_getD (by omega) k
                    have havLt : ∀ k < nCols, avBST.getD 65537 k < 65536 := by
                      intro k hk
                      have hkL : k < activeAv.length := by omega
                      rw [havGet k, list_getD_eq_getElem activeAv 65537 hkL]
                      have hMem : activeAv[k] ∈ decodeU16 actAvPacked := by
                        rw [← hAvDec]; exact List.getElem_mem hkL
                      exact decodeU16_lt_65536 hMem
                    have havInj : ∀ k1 < nCols, ∀ k2 < nCols,
                        avBST.getD 65537 k1 = avBST.getD 65537 k2 → k1 = k2 := by
                      intro k1 hk1 k2 hk2 hEqA
                      have hk1L : k1 < activeAv.length := by omega
                      have hk2L : k2 < activeAv.length := by omega
                      rw [havGet k1, havGet k2,
                          list_getD_eq_getElem activeAv 65537 hk1L,
                          list_getD_eq_getElem activeAv 65537 hk2L] at hEqA
                      have hAvNodup : activeAv.Nodup :=
                        ((isStrictAsc_spec hAvStrict).2).imp (fun h => Nat.ne_of_lt h)
                      exact (List.Nodup.getElem_inj_iff hAvNodup).mp hEqA
                    have hvRowsGet : ∀ j < vCnt,
                        vRowsBST.getD [] j = unpackPairsFO (rowsPacked.getD 0 (vLo + j)) := by
                      intro j hj
                      dsimp only [vRowsBST]
                      have hvPairSort : vRowsPairs.Pairwise (fun p q => p.1 < q.1) := by
                        rw [hvRowsEq, List.pairwise_map]; exact List.pairwise_lt_range
                      have hvPairLen : vRowsPairs.length ≤ 16383 := by
                        rw [hvRowsEq, List.length_map, List.length_range]; omega
                      rw [BST.getD_ofSorted vRowsPairs hvPairSort hvPairLen [] j]
                      apply assocGetD_eq_of_mem hvPairSort
                      rw [hvRowsEq]
                      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
                    cases hBvGuard : Bool.not (Nat.ble (lenList bvGroups 0) 8191)
                    · rw [hBvGuard] at hOk
                      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                      simp only [Bool.not_eq_false', nat_ble_eq_true, lenList_eq, Nat.add_zero] at hBvGuard
                      cases hWPoly : buildWPolyChunks64 loop12 nCols nChunks vCnt avBST powBBST
                          powX64BST vRowsBST bvGroups 0 initWTot 0 [] with
                      | none => rw [hWPoly] at hOk; simp at hOk
                      | some wRes =>
                          rcases wRes with ⟨wPolyBST, wTot, verifiedVTerms⟩
                          rw [hWPoly] at hOk
                          dsimp only at hOk
                          rcases buildWPolyChunks64_sound rfl hnChunksPos hPowX
                            (by omega) hWPoly with
                            ⟨allTriples, hTriplesPair, hTriplesMem, hVerEq, hwLen, hwGet, hwPoly⟩
                          cases hVerGuard : Bool.or (Bool.not (Nat.beq verifiedVTerms expectedVTerms))
                              (Bool.not (Nat.ble (lenList auHints 0) 8191))
                          · rw [hVerGuard] at hOk
                            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_beq_eq_true,
                              nat_ble_eq_true, lenList_eq, Nat.add_zero] at hVerGuard
                            rcases hVerGuard with ⟨hVerExpEq, hauLen⟩
                            have hX2 : 2 ≤ X := by
                              rw [hXDef]
                              have : 2 ^ 1 ≤ 2 ^ (V * wBits + 18) :=
                                Nat.pow_le_pow_right (by decide) (by omega)
                              simpa using this
                            set x64 := powX64BST.getD 0 64
                            have hx64 : x64 = X ^ 64 := hPowX 64 (by decide)
                            set allOnes64 := Nat.div (Nat.sub x64 1) (Nat.sub X 1)
                            have hOnesEq : allOnes64 = evalBase X (List.replicate 64 1) := by
                              dsimp only [allOnes64]
                              rw [nat_div_eq, nat_sub_eq, nat_sub_eq, hx64]
                              exact evalBase_replicate_one_eq_div X 64 hX2
                            set baseChunks := repVal nChunks allOnes64
                            have hBaseEq : baseChunks = List.replicate nChunks allOnes64 :=
                              repVal_eq_replicate nChunks allOnes64
                            cases hPreLMatch : buildPreL64 loop11 nCols baseChunks avBST p256
                                powX64BST sepLByA auHints 0 [] with
                            | none => rw [hPreLMatch] at hOk; simp at hOk
                            | some preLBST =>
                                rw [hPreLMatch] at hOk
                                dsimp only at hOk
                                have hPreL := buildPreL64_sound hOnesEq hBaseEq havLt hp256 hPowX
                                  (by omega) hPreLMatch
                                cases hBuGuard : Bool.not (Nat.ble (lenList buGroups 0) 8191)
                                · rw [hBuGuard] at hOk
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                                  simp only [Bool.not_eq_false', nat_ble_eq_true, lenList_eq,
                                    Nat.add_zero] at hBuGuard
                                  set Xprev := powX64BST.getD 0 63
                                  set Z := Nat.mul x64 x64
                                  have hXprev : Xprev = X ^ 63 := hPowX 63 (by decide)
                                  have hZ : Z = X ^ 64 * X ^ 64 := by
                                    dsimp only [Z]; rw [nat_mul_eq, hx64]
                                  have hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X := by
                                    have hTermLe : ∀ t ∈ allTriples, powBBST.getD 0 t.2.2 ≤ bPowV := by
                                      intro t ht
                                      have htj : t.2.2 < vCnt := (hTriplesMem t ht).2.1
                                      rw [hPowB t.2.2 htj, hbPowVDef]
                                      exact Nat.pow_le_pow_right hBPos (by omega)
                                    have hLe1 := list_sum_map_le
                                      (fun t : ℕ × ℕ × ℕ => powBBST.getD 0 t.2.2) (fun _ => bPowV) hTermLe
                                    have hConst : (allTriples.map (fun _ => bPowV)).sum =
                                        allTriples.length * bPowV := by simp
                                    rw [hConst, ← hVerEq, hVerExpEq] at hLe1
                                    omega
                                  cases hEvalBu : evalAllBu64 loop13 loop11 Xprev X Z
                                      wTot wPolyBST sepRPacked preLBST buGroups 0 [] with
                                  | none => rw [hEvalBu] at hOk; simp at hOk
                                  | some zByBBST =>
                                      rw [hEvalBu] at hOk
                                      dsimp only at hOk
                                      have hZValid := evalAllBu64_sound hX2 hXprev hZ rfl hnChunksPos
                                        (fun t ht => (hTriplesMem t ht).1) hSumLtX hwLen hwGet hwPoly
                                        hPreL (by omega) hEvalBu
                                      have hAllNodup : allTriples.Nodup := by
                                        rw [List.Nodup]
                                        exact hTriplesPair.imp (fun {x y} hxy hEq => by
                                          subst hEq
                                          rcases hxy with h | ⟨_, h⟩ <;> omega)
                                      have hSurjAndCard := allTriples_surj_and_card hTriplesPair
                                        hTriplesMem havInj hvRowsGet hvRowsStrict
                                        (by rw [← hVerEq, hVerExpEq, hExpEq])
                                      have huEndLeVHi : uEnd ≤ vHi := by omega
                                      have huEndLeNG : uEnd ≤ nG := by omega
                                      exact verifyUStep_sound rfl hvBandDef hvShiftDef hvMaskModDef
                                        hSameBand huEndLeVHi huEndLeNG hBPos hPowB hAllNodup
                                        (fun t ht => (hTriplesMem t ht).2.1) hMaxV hSurjAndCard
                                        hSepR hRowsBound hZValid hOk
                                · rw [hBuGuard] at hOk; simp at hOk
                          · rw [hVerGuard] at hOk; simp at hOk
                    · rw [hBvGuard] at hOk; simp at hOk
                  · rw [hAvBad] at hOk; simp at hOk
            · rw [hXGuard] at hOk; simp at hOk
          · -- expectedVTerms = 0: every row[v] in [vLo, vHi) is empty!
            have hExpZero : expectedVTerms = 0 := by simpa [nat_beq_eq_true] using hExp0
            rw [hExpZero] at hExpEq
            have hRowVNil : ∀ v, vLo ≤ v → v < vHi → unpackPairsFO (rowsPacked.getD 0 v) = [] := by
              intro v hvLo hvHi
              have hj : v - vLo < vCnt := by omega
              have hvEq : vLo + (v - vLo) = v := by omega
              have hMem := List.mem_map_of_mem (List.mem_range.mpr hj)
                (f := fun j => (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length)
              have hLe := list_mem_le_sum hMem
              have hLen0 : (unpackPairsFO (rowsPacked.getD 0 (vLo + (v - vLo)))).length = 0 := by
                omega
              rw [hvEq] at hLen0
              exact List.length_eq_zero_iff.mp hLen0
            intro u _ _
            refine ⟨fun v hvLo hvHi _ _ _ _ q hq => ?_, fun huVLo huVHi p hp => ?_⟩
            · rw [hRowVNil v hvLo hvHi] at hq; nomatch hq
            · rw [hRowVNil u huVLo huVHi] at hp; nomatch hp
    · rw [hBadParam] at hOk; simp at hOk
  · -- Empty tile (vHi ≤ vLo ∨ uEnd ≤ uLo)
    simp only [Bool.or_eq_true, nat_ble_eq_true] at hEmptyTile
    intro u huLo huEnd
    rcases hEmptyTile with hvEmpty | huEmpty
    · refine ⟨fun v hvLo hvHi => by omega, fun huVLo huVHi => by omega⟩
    · omega

theorem checkProductTile_sound
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {sepRPacked rowsPacked : BST ℕ}
    {nL nR nG uLo uCnt vLo V wBits actAvPacked : ℕ}
    {bvGroups auHints buGroups : List (ℕ × ℕ)}
    (hSepR : ∀ b < nR,
      (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
      ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true)
    (hRowsBound : ∀ u < nG, ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 u), p.1 < nL ∧ p.2 < nR)
    (hOk : checkProductTile sepLByA sepRPacked rowsPacked sepGByA nG uLo uCnt vLo V wBits
      actAvPacked bvGroups auHints buGroups = true) :
    TilePairChecks sepLByA sepRByA rowsPacked sepGByA
      uLo (min (min nG (vLo + V)) (uLo + uCnt)) vLo (min nG (vLo + V)) :=
by
  unfold checkProductTile at hOk
  rw [seqBST_eq] at hOk
  exact checkProductTileAux_sound pow256BST_spec hSepR hRowsBound hOk

/-- Membership of `(u, v)` in the `2D` rectangle covered by tile `(uLo, uCnt, vLo, V)` clipped to
`nG` and `vHi`. -/
def InTileRect (nG : ℕ) (tile : ℕ × ℕ × ℕ × ℕ) (u v : ℕ) : Prop :=
  let (uLo, uCnt, vLo, V) := tile
  let vHi := min nG (vLo + V)
  uLo ≤ u ∧ u < min vHi (uLo + uCnt) ∧ vLo ≤ v ∧ v < vHi

private theorem checkTileListCovers_goBand_sound (nG : ℕ) (P : ℕ → ℕ → Prop) :
    ∀ (tiles : List (ℕ × ℕ × ℕ × ℕ)) (curV curVWidth curU : ℕ),
      checkTileListCovers.goBand nG curV curVWidth curU tiles = true →
      (∀ u v, u ≤ v → v < min nG curV → P u v) →
      (∀ u v, u ≤ v → curV ≤ v → v < min nG (curV + curVWidth) →
        u < min (min nG (curV + curVWidth)) curU → P u v) →
      (∀ t ∈ tiles, ∀ u v, u ≤ v → InTileRect nG t u v → P u v) →
      ∀ u v, u ≤ v → v < nG → P u v
  | [], curV, curVWidth, curU, hGo, hPrevBands, hCurBand, _ => by
      unfold checkTileListCovers.goBand at hGo
      simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at hGo
      have hvHiEq : (if nG ≤ curV + curVWidth then nG else curV + curVWidth) =
          min nG (curV + curVWidth) := by
        by_cases h : nG ≤ curV + curVWidth <;> simp [h]; omega
      rw [hvHiEq] at hGo
      rcases hGo with ⟨hvHiLeU, hnGLeVHi⟩
      intro u v huv hvLt
      by_cases hv : v < curV
      · exact hPrevBands u v huv (lt_min hvLt hv)
      · apply hCurBand u v huv (by omega) (by omega)
        omega
  | (uLo, uCnt, vLo, V) :: rest, curV, curVWidth, curU, hGo, hPrevBands, hCurBand, hTiles => by
      unfold checkTileListCovers.goBand at hGo
      have hHeadTile : ∀ u v, u ≤ v → InTileRect nG (uLo, uCnt, vLo, V) u v → P u v :=
        hTiles (uLo, uCnt, vLo, V) List.mem_cons_self
      have hRestTiles : ∀ t ∈ rest, ∀ u v, u ≤ v → InTileRect nG t u v → P u v :=
        fun t ht => hTiles t (List.mem_cons_of_mem _ ht)
      by_cases hSame : vLo = curV ∧ V = curVWidth
      · rcases hSame with ⟨rfl, rfl⟩
        simp only [Nat.beq_refl, Bool.and_self, ↓reduceIte] at hGo
        by_cases huLe : uLo ≤ curU
        · rw [Nat.ble_eq.mpr huLe] at hGo
          simp only [↓reduceIte, nat_ble_eq_true, nat_add_eq] at hGo
          let nxtU := if curU ≤ uLo + uCnt then uLo + uCnt else curU
          refine checkTileListCovers_goBand_sound nG P rest vLo V nxtU hGo
            hPrevBands (fun u v huv hv1 hv2 huLt => ?_) hRestTiles
          by_cases huOld : u < curU
          · exact hCurBand u v huv hv1 hv2 (by omega)
          · apply hHeadTile u v huv
            dsimp only [InTileRect]
            have hNxt : u < nxtU := by omega
            refine ⟨by omega, ?_, hv1, hv2⟩
            dsimp only [nxtU] at hNxt
            by_cases hcmp : curU ≤ uLo + uCnt
            · simp only [hcmp, ↓reduceIte] at hNxt; omega
            · simp only [hcmp, ↓reduceIte] at hNxt; omega
        · have huLeF : Nat.ble uLo curU = false := by simp; omega
          rw [huLeF] at hGo; simp at hGo
      · have hSameF : Bool.and (Nat.beq vLo curV) (Nat.beq V curVWidth) = false := by
          simp only [Bool.and_eq_false_iff, nat_beq_eq_false]
          omega
        rw [hSameF] at hGo
        simp only [Bool.false_eq_true, ↓reduceIte] at hGo
        have hPrevVHiEq : (if Nat.ble nG (Nat.add curV curVWidth) then nG else Nat.add curV curVWidth) =
            min nG (curV + curVWidth) := by
          simp only [nat_ble_eq_true, nat_add_eq]
          by_cases h : nG ≤ curV + curVWidth <;> simp [h]; omega
        rw [hPrevVHiEq] at hGo
        cases hTrans : Bool.and (Nat.ble (min nG (curV + curVWidth)) curU)
            (Bool.and (Nat.ble vLo (min nG (curV + curVWidth)))
              (Bool.and (Nat.ble 1 V) (Nat.beq uLo 0)))
        · rw [hTrans] at hGo; simp at hGo
        · rw [hTrans] at hGo
          simp only [↓reduceIte] at hGo
          simp only [Bool.and_eq_true, nat_ble_eq_true, nat_beq_eq_true] at hTrans
          rcases hTrans with ⟨hPrevDone, hvLoLePrev, _, huLo0⟩
          subst huLo0
          refine checkTileListCovers_goBand_sound nG P rest vLo V uCnt hGo
            (fun u v huv hvLt => ?_)
            (fun u v huv hv1 hv2 huLt => ?_)
            hRestTiles
          · by_cases hvOld : v < curV
            · exact hPrevBands u v huv (by omega)
            · exact hCurBand u v huv (by omega) (by omega) (by omega)
          · apply hHeadTile u v huv
            dsimp only [InTileRect]
            exact ⟨Nat.zero_le u, by simpa using huLt, hv1, hv2⟩

theorem checkTileListCovers_sound {nG : ℕ} {tiles : List (ℕ × ℕ × ℕ × ℕ)} {P : ℕ → ℕ → Prop}
    (hCov : checkTileListCovers nG tiles = true)
    (hTiles : ∀ t ∈ tiles, ∀ u v, u ≤ v → InTileRect nG t u v → P u v) :
    ∀ u v, u ≤ v → v < nG → P u v := by
  unfold checkTileListCovers at hCov
  by_cases hnG0 : nG = 0
  · subst hnG0; intro _ _ _ hv; nomatch hv
  · have hnG0F : Nat.beq nG 0 = false := by simp [hnG0]
    rw [hnG0F] at hCov
    simp only [Bool.false_eq_true, ↓reduceIte] at hCov
    cases tiles with
    | nil => simp at hCov
    | cons first rest =>
        rcases first with ⟨uLo, uCnt, vLo, V⟩
        dsimp only at hCov
        cases hInit : Bool.and (Nat.beq vLo 0) (Bool.and (Nat.ble 1 V) (Nat.beq uLo 0))
        · rw [hInit] at hCov; simp at hCov
        · rw [hInit] at hCov
          simp only [↓reduceIte] at hCov
          simp only [Bool.and_eq_true, nat_beq_eq_true, nat_ble_eq_true] at hInit
          rcases hInit with ⟨rfl, _, rfl⟩
          refine checkTileListCovers_goBand_sound nG P rest 0 V uCnt hCov
            (fun _ _ _ hv => by simp at hv)
            (fun u v huv hv1 hv2 huLt => ?_)
            (fun t ht => hTiles t (List.mem_cons_of_mem _ ht))
          apply hTiles (0, uCnt, 0, V) List.mem_cons_self u v huv
          dsimp only [InTileRect]
          exact ⟨Nat.zero_le u, by simpa using huLt, hv1, hv2⟩

end

end TruthMines.ShannonCapacitySevenCycle
