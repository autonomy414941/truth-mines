module

public import TruthMines.Results.CageUpperBounds.FrobCayley7_10
public import TruthMines.Results.CageUpperBounds.GirthBridge

/-!
# Explicit `15,062`-Vertex Connected Bipartite `7`-Regular Graph of Girth `10` (`n(7, 10) ≤ 15,062`)

Constructs and certifies in Lean 4 (`0 sorry`, `0 native_decide`) an explicit connected bipartite
`7`-regular simple Cayley graph on the semidirect Frobenius group `Frob7_10Elem`
(`C_443 ⋊_218 C_34`, order `443 * 34 = 15,062`) of exact girth `10`, establishing the improved
upper bound

`n(7, 10) ≤ 15,062`,

which reduces the prior best bound `n(7, 10) ≤ 24,360` (K. Hashimoto, December 2026, bipartite
Cayley graph on `PGL(2, 29)`, verified on Leaps in Bounds `cage-7-10-upper-24360`) by `9,298`
vertices (`38.2%`), Quantavane's November 2026 bound `n(7, 10) ≤ 30,940` by `15,878` vertices,
and Lazebnik, Ustimenko, and Woldar's classical 1997 bound `n(7, 10) ≤ 33,614` by `18,552`
vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CageUpperBounds

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-! ### Pure-`ℕ` Arithmetic Mirror of `Frob7_10Elem` -/

theorem toNat7_one : (1 : Frob7_10Elem).toNat = 0 := by
  unfold Frob7_10Elem.toNat
  simp

theorem toNat7_ofNat {n : ℕ} (hn : n < 15062) : (Frob7_10Elem.ofNat n).toNat = n := by
  have hx : n / 34 < 443 := by omega
  have hy : n % 34 < 34 := by omega
  unfold Frob7_10Elem.ofNat Frob7_10Elem.toNat
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  omega

/-- Fast `ℕ`-encoded group multiplication matching `Frob7_10Elem` multiplication under `toNat`. -/
def fastMul7 (a b : ℕ) : ℕ :=
  ((a / 34 + fastPow218 (a % 34) * (b / 34)) % 443) * 34 + (a % 34 + b % 34) % 34

theorem toNat7_mul_eq_fastMul7 (g h : Frob7_10Elem) :
    (g * h).toNat = fastMul7 g.toNat h.toNat := by
  have hgy : g.y.val < 34 := ZMod.val_lt g.y
  have hhy : h.y.val < 34 := ZMod.val_lt h.y
  have hgx_div : g.toNat / 34 = g.x.val := by
    unfold Frob7_10Elem.toNat; omega
  have hgy_mod : g.toNat % 34 = g.y.val := by
    unfold Frob7_10Elem.toNat; omega
  have hhx_div : h.toNat / 34 = h.x.val := by
    unfold Frob7_10Elem.toNat; omega
  have hhy_mod : h.toNat % 34 = h.y.val := by
    unfold Frob7_10Elem.toNat; omega
  unfold fastMul7
  rw [hgx_div, hgy_mod, hhx_div, hhy_mod, ← Frob7_10Elem.rPow_val g.y]
  unfold Frob7_10Elem.toNat
  simp only [Frob7_10Elem.mul_x, Frob7_10Elem.mul_y, ZMod.val_add, ZMod.val_mul]
  have hmod : (g.x.val + (Frob7_10Elem.rPow g.y).val * h.x.val % 443) % 443 =
      (g.x.val + (Frob7_10Elem.rPow g.y).val * h.x.val) % 443 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod]

theorem inv7_eq_of_fastMul7_zero {g h : Frob7_10Elem} (hmul : fastMul7 g.toNat h.toNat = 0) :
    g⁻¹ = h := by
  have h1 : (g * h).toNat = (1 : Frob7_10Elem).toNat := by
    rw [toNat7_mul_eq_fastMul7, hmul, toNat7_one]
  have hgh : g * h = 1 := Frob7_10Elem.toNat_injective h1
  calc
    g⁻¹ = g⁻¹ * (g * h) := by rw [hgh, mul_one]
    _ = h := inv_mul_cancel_left g h

/-! ### Generating Set, Bipartite Parity, and Witness Cayley Graph -/

/-- The `7` symmetric odd-parity generator codes in `0 .. 15,061` (`x * 34 + y`). -/
def genCodes7_10 : List ℕ :=
  [17, 37, 8463, 1433, 11725, 1373, 769]

/-- O(1) inverse code table on the `7` generators in `genCodes7_10` (`17` is an involution). -/
def fastInvGen7_10 : ℕ → ℕ
  | 17 => 17
  | 37 => 8463
  | 8463 => 37
  | 1433 => 11725
  | 11725 => 1433
  | 1373 => 769
  | 769 => 1373
  | _ => 0

private theorem genCodes7_10_lt : ∀ c ∈ genCodes7_10, c < 15062 := by decide

private theorem genCodes7_10_nodup : genCodes7_10.Nodup := by decide

private theorem zero_not_mem_genCodes7_10 : 0 ∉ genCodes7_10 := by decide

private theorem genCodes7_10_odd_y : ∀ c ∈ genCodes7_10, (c % 34) % 2 = 1 := by decide

private theorem genCodes7_10_inv_spec :
    ∀ c ∈ genCodes7_10,
      fastInvGen7_10 c ∈ genCodes7_10 ∧ fastInvGen7_10 c < 15062 ∧
        fastMul7 c (fastInvGen7_10 c) = 0 := by
  decide

/-- The `7`-element symmetric generating list in `Frob7_10Elem`. -/
def genS7_10 : List Frob7_10Elem :=
  genCodes7_10.map Frob7_10Elem.ofNat

theorem genS7_10_map_toNat : genS7_10.map Frob7_10Elem.toNat = genCodes7_10 := by
  unfold genS7_10
  rw [List.map_map]
  conv_rhs => rw [← List.map_id genCodes7_10]
  apply List.map_congr_left
  intro c hc
  exact toNat7_ofNat (genCodes7_10_lt c hc)

theorem genS7_10_nodup : genS7_10.Nodup :=
  List.Nodup.of_map Frob7_10Elem.toNat (by rw [genS7_10_map_toNat]; exact genCodes7_10_nodup)

theorem genS7_10_one_not_mem : (1 : Frob7_10Elem) ∉ genS7_10 := by
  intro h
  have hm : (1 : Frob7_10Elem).toNat ∈ genS7_10.map Frob7_10Elem.toNat := List.mem_map_of_mem h
  rw [toNat7_one, genS7_10_map_toNat] at hm
  exact zero_not_mem_genCodes7_10 hm

private theorem ofNat7_inv_eq_of_mem {c : ℕ} (hc : c ∈ genCodes7_10) :
    (Frob7_10Elem.ofNat c)⁻¹ = Frob7_10Elem.ofNat (fastInvGen7_10 c) := by
  obtain ⟨_, hlt_inv, hmul⟩ := genCodes7_10_inv_spec c hc
  apply inv7_eq_of_fastMul7_zero
  rwa [toNat7_ofNat (genCodes7_10_lt c hc), toNat7_ofNat hlt_inv]

theorem genS7_10_symm : ∀ s ∈ genS7_10, s⁻¹ ∈ genS7_10 := by
  intro s hs
  unfold genS7_10 at hs ⊢
  rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
  rw [ofNat7_inv_eq_of_mem hc]
  exact List.mem_map_of_mem (genCodes7_10_inv_spec c hc).1

theorem genS7_10_inv_toNat : ∀ s ∈ genS7_10, s⁻¹.toNat = fastInvGen7_10 s.toNat := by
  intro s hs
  unfold genS7_10 at hs
  rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
  rw [ofNat7_inv_eq_of_mem hc, toNat7_ofNat (genCodes7_10_lt c hc),
    toNat7_ofNat (genCodes7_10_inv_spec c hc).2.1]

/-- Boolean bipartition homomorphism `y.val % 2 == 1` on `C_443 ⋊ C_34`. -/
def parity7_10 (g : Frob7_10Elem) : Bool :=
  decide (g.y.val % 2 = 1)

theorem parity7_10_step :
    ∀ (u : Frob7_10Elem), ∀ s ∈ genS7_10, parity7_10 (u * s) = !parity7_10 u := by
  intro u s hs
  unfold genS7_10 at hs
  rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
  have hodd : (Frob7_10Elem.ofNat c).y.val % 2 = 1 := by
    have hcy : c % 34 < 34 := by omega
    unfold Frob7_10Elem.ofNat
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hcy]
    exact genCodes7_10_odd_y c hc
  unfold parity7_10
  simp only [Frob7_10Elem.mul_y, ZMod.val_add]
  have hmod2 : ((u.y.val + (Frob7_10Elem.ofNat c).y.val) % 34) % 2 =
      (u.y.val + (Frob7_10Elem.ofNat c).y.val) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 34)
  rw [hmod2]
  by_cases hu : u.y.val % 2 = 1
  · have hsum : (u.y.val + (Frob7_10Elem.ofNat c).y.val) % 2 ≠ 1 := by omega
    simp [hu, hsum]
  · have hsum : (u.y.val + (Frob7_10Elem.ofNat c).y.val) % 2 = 1 := by omega
    simp [hu, hsum]

/-- The `15,062`-vertex bipartite witness simple graph `Cayley(C_443 ⋊ C_34, genS7_10)`. -/
abbrev witnessGraph7_10 : SimpleGraph Frob7_10Elem :=
  cayleyGraph genS7_10 genS7_10_one_not_mem genS7_10_symm

theorem witnessGraph7_10_isRegular : witnessGraph7_10.IsRegularOfDegree 7 := by
  have hlen : genS7_10.length = 7 := rfl
  exact hlen ▸ cayleyGraph_isRegular genS7_10 genS7_10_one_not_mem genS7_10_symm genS7_10_nodup

/-! ### Algebraic Proof of Connectivity -/

private theorem inv_441_mod_443 : (221 : ZMod 443) * 441 = 1 := by
  have h1 : (221 : ZMod 443) * 441 = ((221 * 441 : ℕ) : ZMod 443) := by norm_num
  rw [h1, ← ZMod.natCast_mod (221 * 441) 443]
  norm_num

private theorem inv_3_mod_34 : (23 : ZMod 34) * (Frob7_10Elem.ofNat 37).y = 1 := by
  unfold Frob7_10Elem.ofNat
  dsimp only
  have h3 : (37 % 34 : ℕ) = 3 := by decide
  rw [h3]
  have h1 : (23 : ZMod 34) * ((3 : ℕ) : ZMod 34) = ((23 * 3 : ℕ) : ZMod 34) := by norm_num
  rw [h1, ← ZMod.natCast_mod (23 * 3) 34]
  norm_num

private theorem comm_s0_s1_7_10_eq :
    Frob7_10Elem.ofNat 17 * Frob7_10Elem.ofNat 37 *
      (Frob7_10Elem.ofNat 17)⁻¹ * (Frob7_10Elem.ofNat 37)⁻¹ =
    ⟨(441 : ZMod 443), 0⟩ := by
  apply Frob7_10Elem.toNat_injective
  have hc0 : (17 : ℕ) ∈ genCodes7_10 := by decide
  have hc1 : (37 : ℕ) ∈ genCodes7_10 := by decide
  rw [ofNat7_inv_eq_of_mem hc0, ofNat7_inv_eq_of_mem hc1]
  simp only [toNat7_mul_eq_fastMul7, fastInvGen7_10]
  rw [toNat7_ofNat (by decide), toNat7_ofNat (by decide),
    toNat7_ofNat (by decide)]
  have hfast : fastMul7 (fastMul7 (fastMul7 17 37) 17) 8463 = 14994 := by decide
  have hrhs : (⟨(441 : ZMod 443), 0⟩ : Frob7_10Elem).toNat = 14994 := by
    unfold Frob7_10Elem.toNat
    dsimp only
    have hv : ((441 : ZMod 443)).val = 441 := by
      change ((441 : ℕ) : ZMod 443).val = 441
      rw [ZMod.val_natCast]
    simp [hv]
  rw [hfast, hrhs]

theorem witnessGraph7_10_connected : witnessGraph7_10.Connected := by
  apply cayley_connected_of_forall_reachable
  intro g
  let s₀ : Frob7_10Elem := Frob7_10Elem.ofNat 17
  let s₁ : Frob7_10Elem := Frob7_10Elem.ofNat 37
  have hs₀_mem : s₀ ∈ genS7_10 := List.mem_map_of_mem (by decide : (17 : ℕ) ∈ genCodes7_10)
  have hs₁_mem : s₁ ∈ genS7_10 := List.mem_map_of_mem (by decide : (37 : ℕ) ∈ genCodes7_10)
  have hrs₀ : witnessGraph7_10.Reachable 1 s₀ :=
    cayley_reachable_one_of_mem genS7_10 genS7_10_one_not_mem genS7_10_symm hs₀_mem
  have hrs₁ : witnessGraph7_10.Reachable 1 s₁ :=
    cayley_reachable_one_of_mem genS7_10 genS7_10_one_not_mem genS7_10_symm hs₁_mem
  let c : Frob7_10Elem := s₀ * s₁ * s₀⁻¹ * s₁⁻¹
  have hrc : witnessGraph7_10.Reachable 1 c := by
    apply cayley_reachable_mul
    · apply cayley_reachable_mul
      · exact cayley_reachable_mul _ _ _ hrs₀ hrs₁
      · exact cayley_reachable_inv _ _ _ hrs₀
    · exact cayley_reachable_inv _ _ _ hrs₁
  have hc_val : c = ⟨(441 : ZMod 443), 0⟩ := comm_s0_s1_7_10_eq
  let m : ℕ := ((23 : ZMod 34) * g.y).val
  have hrm : witnessGraph7_10.Reachable 1 (s₁ ^ m) :=
    cayley_reachable_pow _ _ _ hrs₁ m
  have hm_y : (s₁ ^ m).y = g.y := by
    rw [Frob7_10Elem.pow_y]
    have hcast : (m : ZMod 34) = (23 : ZMod 34) * g.y := ZMod.natCast_zmod_val _
    rw [hcast]
    calc
      (23 : ZMod 34) * g.y * s₁.y = g.y * ((23 : ZMod 34) * s₁.y) := by ring
      _ = g.y * 1 := by rw [inv_3_mod_34]
      _ = g.y := mul_one _
  let dx : ZMod 443 := g.x - (s₁ ^ m).x
  let k : ℕ := ((221 : ZMod 443) * dx).val
  have hrk : witnessGraph7_10.Reachable 1 (c ^ k) :=
    cayley_reachable_pow _ _ _ hrc k
  have hk_val : c ^ k = ⟨dx, 0⟩ := by
    rw [hc_val, Frob7_10Elem.pure_x_pow]
    ext
    · simp only
      have hcast : (k : ZMod 443) = (221 : ZMod 443) * dx := ZMod.natCast_zmod_val _
      rw [hcast]
      calc
        (221 : ZMod 443) * dx * 441 = dx * ((221 : ZMod 443) * 441) := by ring
        _ = dx * 1 := by rw [inv_441_mod_443]
        _ = dx := mul_one _
    · rfl
  have hprod : c ^ k * s₁ ^ m = g := by
    rw [hk_val]
    ext
    · simp [dx]
    · simp [hm_y]
  rw [← hprod]
  exact cayley_reachable_mul _ _ _ hrk hrm

/-! ### Fast Pure-Kernel Non-Backtracking Word Certification -/

/-- Strict `Nat` forcing primitive: reduces `n` to a flat `nat_lit` via kernel `Nat.add`. -/
def forceNatK7 {α : Type} (d : α) (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) d f

/-- State summary `(head?.map toNat, prod.toNat)` of a non-backtracking word in `Frob7_10Elem`. -/
def wordState7_10 (L : List Frob7_10Elem) : Option ℕ × ℕ :=
  (L.head?.map Frob7_10Elem.toNat, L.prod.toNat)

/-- Fast `ℕ`-state generator for non-backtracking words of exact length `k`. -/
def fastNBStates7_10 : ℕ → List (Option ℕ × ℕ)
  | 0 => [(none, 0)]
  | k + 1 =>
      (fastNBStates7_10 k).flatMap fun st =>
        (genCodes7_10.filter fun c =>
          match st.1 with
          | none => true
          | some c₂ => Bool.not (Nat.beq c₂ (fastInvGen7_10 c))).map fun c =>
            forceNatK7 (none, 0) (fastMul7 c st.2) fun p => (some c, p)

private theorem bne_toNat7_iff (a b : Frob7_10Elem) :
    (a != b) = Bool.not (Nat.beq a.toNat b.toNat) := by
  by_cases h : a = b
  · subst h
    simp [Nat.beq_refl]
  · have hne : a.toNat ≠ b.toNat := fun heq => h (Frob7_10Elem.toNat_injective heq)
    rw [bne_iff_ne.mpr h]
    cases hbeq : Nat.beq a.toNat b.toNat
    · rfl
    · exfalso
      exact hne (Nat.eq_of_beq_eq_true hbeq)

private theorem filter_map_step7_10 (L : List Frob7_10Elem) :
    ((genS7_10.filter fun s =>
        match L with
        | [] => true
        | s₂ :: _ => s₂ != s⁻¹).map (wordState7_10 ∘ fun s => s :: L)) =
      ((genCodes7_10.filter fun c =>
        match (wordState7_10 L).1 with
        | none => true
        | some c₂ => Bool.not (Nat.beq c₂ (fastInvGen7_10 c))).map fun c =>
          forceNatK7 (none, 0) (fastMul7 c (wordState7_10 L).2) fun p => (some c, p)) := by
  rw [← genS7_10_map_toNat, List.filter_map, List.map_map]
  have hfilt :
      genS7_10.filter (fun s =>
          match L with
          | [] => true
          | s₂ :: _ => s₂ != s⁻¹) =
        genS7_10.filter ((fun c =>
          match (wordState7_10 L).1 with
          | none => true
          | some c₂ => Bool.not (Nat.beq c₂ (fastInvGen7_10 c))) ∘ Frob7_10Elem.toNat) := by
    apply List.filter_congr
    intro s hs
    cases L with
    | nil => rfl
    | cons s₂ tl =>
        simp only [Function.comp_apply, wordState7_10, List.head?_cons, Option.map_some]
        rw [bne_toNat7_iff s₂ s⁻¹, genS7_10_inv_toNat s hs]
  rw [hfilt]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, wordState7_10, List.head?_cons, Option.map_some, List.prod_cons,
    toNat7_mul_eq_fastMul7]
  rfl

theorem map_wordState7_10_nbWordsExact (k : ℕ) :
    (nbWordsExact genS7_10 k).map wordState7_10 = fastNBStates7_10 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [nbWordsExact, fastNBStates7_10, List.map_flatMap, List.map_map]
      rw [← ih, List.flatMap_map]
      apply List.flatMap_congr
      intro L _
      cases L with
      | nil => exact filter_map_step7_10 []
      | cons s₂ tl => exact filter_map_step7_10 (s₂ :: tl)

/-- Fast list of `1,814` `ℕ`-encoded group products of all non-backtracking words of length `≤ 4`. -/
def fastNBProds7_10UpTo4 : List ℕ :=
  ((List.range 5).flatMap fastNBStates7_10).map Prod.snd

theorem nbWords7_10UpTo4_map_prod_toNat :
    (nbWordsUpTo genS7_10 4).map (fun L => Frob7_10Elem.toNat L.prod) = fastNBProds7_10UpTo4 := by
  have hcomp : (fun L : List Frob7_10Elem => Frob7_10Elem.toNat L.prod) =
      Prod.snd ∘ wordState7_10 := rfl
  rw [hcomp, ← List.map_map]
  unfold nbWordsUpTo fastNBProds7_10UpTo4
  apply congrArg (List.map Prod.snd)
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  exact map_wordState7_10_nbWordsExact k

theorem fastNBProds7_10UpTo4_sorted_inc :
    isStrictlyIncBool (fuelMergeSort 11 2048 fastNBProds7_10UpTo4) = true := by
  decide +kernel

theorem witnessGraph7_10_ten_le_egirth : (10 : ℕ∞) ≤ witnessGraph7_10.egirth := by
  have hnd : ((nbWordsUpTo genS7_10 4).map (fun L => Frob7_10Elem.toNat L.prod)).Nodup := by
    rw [nbWords7_10UpTo4_map_prod_toNat]
    exact nodup_of_fuelMergeSort 11 2048 fastNBProds7_10UpTo4 fastNBProds7_10UpTo4_sorted_inc
  exact le_egirth_even_of_bipartite_nbWords_nodup genS7_10 genS7_10_one_not_mem genS7_10_symm
    parity7_10 parity7_10_step Frob7_10Elem.toNat 4 hnd

/-! ### Explicit Simple `10`-Cycle Witness and Exact Girth `10` -/

/-- `ℕ` codes of the `10` steps of an explicit simple `10`-cycle from `1`. -/
def witnessCycle10Codes : List ℕ :=
  [37, 17, 37, 17, 11725, 8463, 769, 11725, 37, 17]

/-- Explicit closed `10`-step cycle in `witnessGraph7_10` starting and ending at `1`. -/
def witnessCycle10Steps : List Frob7_10Elem :=
  witnessCycle10Codes.map Frob7_10Elem.ofNat

/-- Fast `ℕ`-encoded list product matching `(L.prod).toNat`. -/
def fastProd7_10 : List ℕ → ℕ
  | [] => 0
  | c :: cs => fastMul7 c (fastProd7_10 cs)

private theorem toNat7_list_prod :
    ∀ (L : List Frob7_10Elem), L.prod.toNat = fastProd7_10 (L.map Frob7_10Elem.toNat)
  | [] => toNat7_one
  | s :: tl => by
      simp only [List.prod_cons, List.map_cons, fastProd7_10, toNat7_mul_eq_fastMul7]
      rw [toNat7_list_prod tl]

/-- Fast `ℕ`-encoded vertex support matching `(reconSupport u L).map toNat`. -/
def fastReconSupport7_10 : ℕ → List ℕ → List ℕ
  | u, [] => [u]
  | u, c :: cs => u :: fastReconSupport7_10 (fastMul7 u c) cs

private theorem map_toNat7_reconSupport :
    ∀ (u : Frob7_10Elem) (L : List Frob7_10Elem),
      (reconSupport u L).map Frob7_10Elem.toNat =
        fastReconSupport7_10 u.toNat (L.map Frob7_10Elem.toNat)
  | u, [] => rfl
  | u, s :: tl => by
      simp only [reconSupport, List.map_cons, fastReconSupport7_10, ← toNat7_mul_eq_fastMul7]
      rw [map_toNat7_reconSupport (u * s) tl]

private theorem witnessCycle10Codes_sub :
    ∀ c ∈ witnessCycle10Codes, c ∈ genCodes7_10 := by decide

private theorem witnessCycle10Steps_map_toNat :
    witnessCycle10Steps.map Frob7_10Elem.toNat = witnessCycle10Codes := by
  unfold witnessCycle10Steps
  rw [List.map_map]
  conv_rhs => rw [← List.map_id witnessCycle10Codes]
  apply List.map_congr_left
  intro c hc
  exact toNat7_ofNat (genCodes7_10_lt c (witnessCycle10Codes_sub c hc))

theorem witnessGraph7_10_egirth_and_girth :
    witnessGraph7_10.egirth = 10 ∧ witnessGraph7_10.girth = 10 := by
  refine egirth_eq_and_girth_eq_of_cycleSteps genS7_10 genS7_10_one_not_mem genS7_10_symm
    10 (by omega) witnessGraph7_10_ten_le_egirth witnessCycle10Steps ?_ rfl ?_ ?_
  · intro s hs
    rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
    exact List.mem_map_of_mem (witnessCycle10Codes_sub c hc)
  · apply Frob7_10Elem.toNat_injective
    rw [toNat7_list_prod, witnessCycle10Steps_map_toNat, toNat7_one]
    decide
  · apply List.Nodup.of_map Frob7_10Elem.toNat
    have htail_map (l : List Frob7_10Elem) :
        l.tail.map Frob7_10Elem.toNat = (l.map Frob7_10Elem.toNat).tail := by
      cases l <;> rfl
    rw [htail_map, map_toNat7_reconSupport, toNat7_one, witnessCycle10Steps_map_toNat]
    decide

theorem witnessGraph7_10_girth : witnessGraph7_10.girth = 10 :=
  witnessGraph7_10_egirth_and_girth.2

theorem witnessGraph7_10_isRegularGirth : IsRegularGirthGraph witnessGraph7_10 7 10 :=
  ⟨witnessGraph7_10_connected, witnessGraph7_10_isRegular, witnessGraph7_10_girth⟩

/-- Machine-checked upper bound `n(7, 10) ≤ 15,062`. -/
theorem cageOrder_7_10_le_15062 : CageOrderUpperBound 7 10 15062 := by
  refine ⟨Frob7_10Elem, inferInstance, inferInstance, witnessGraph7_10, inferInstance, ?_,
    witnessGraph7_10_isRegularGirth⟩
  rw [Frob7_10Elem.card_eq]

end TruthMines.Results.CageUpperBounds
