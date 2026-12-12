import TruthMines.AndrewsCurtisConjecture.ElementaryMovesAndAbelianizationBarrier

/-!
# Akbulut-Kirby & Higman-Miller-Schupp Quotient Collapse Barriers, Endomorphism Functoriality, and the Wada-MMS Meridian Theorem

This module establishes the structural group-theoretic barriers and three-generator stabilization
reductions for the **Andrews-Curtis Conjecture** and the **Akbulut-Kirby landmark family** $AK(n)$:

1. **The Akbulut-Kirby, Two-Generator Higman-Neumann, and Length-14 Miller-Schupp Families**:
   - Defines `akbulutKirbyPresentation n` ($\langle x, y \mid x y x = y x y,\; x^n = y^{n+1} \rangle$),
     `higmanTwoGenPresentation n k` ($\langle x, y \mid x^{-1} y^n x = y^{n+1},\; y^{-1} x^k y = x^{k+1} \rangle$,
     whose $n = k = 2$ specialization is the classical length-14 benchmark $P_1$), and the
     length-14 Miller-Schupp frontier presentations.
   - Computes $\det E(AK(n)) = -1$ and $\det E(\mathrm{Higman}_2(n, k)) = -1$ for all parameters.
2. **Unconditional Group-Theoretic Triviality and Universal Quotient / Representation Collapse Barriers**:
   - Proves unconditionally for **every** $n \in \mathbb{N}$ that $AK(n)$ presents the trivial group
     (`akbulutKirby_presents_trivial_group`), for **every** $n, k \ge 1$ that
     `higmanTwoGenPresentation n k` presents the trivial group (`higmanTwoGen_presents_trivial_group`),
     and that the positive-twist Miller-Schupp benchmark `millerSchuppTwoPos` presents the trivial
     group (`millerSchuppTwoPos_presents_trivial_group`).
   - Deduces the **Universal Quotient and Representation-Variety Collapse Barrier**
     (`universal_quotient_representation_collapse`, `akbulutKirby_quotient_collapse_barrier`):
     for every target group $H$ (finite, nilpotent/Magnus lower-central-series quotient, solvable,
     or linear), the relator-vanishing homomorphism set $\mathrm{Hom}_{\mathrm{rel}}(P, H)$ collapses
     to $\{1\}$, matching `trivialPresentation 2` identically and ruling out any quotient-group or
     representation-counting obstruction on $AK(n)$ ($n \ge 3$).
3. **Endomorphism Functoriality, Destabilization Elimination, Graph-Stabilization Equivalence, and
   the Wada-MMS Meridian Theorem (`acEquiv_comp_monoidHom`,
   `stablyACTrivial_iff_exists_stabChain_acTrivial`, `acEquiv_eliminate_trivial_generator`,
   `acTrivial_threeGen_graph_stabilization_iff`, `mmsPresentation_acTrivial_of_meridian`,
   `mms_shehperLisitsa_stabilization_iff`)**:
   - Proves that every monoid endomorphism $\varphi : F_r \to* F_r$ preserves `ACEquiv`.
   - Proves structural trivial-generator elimination (`acEquiv_eliminate_trivial_generator`) and
     graph-relator substitution (`acEquiv_subst_last_generator`), showing without extra axioms that
     $\langle x, y, z \mid R_1(x, y, z), R_2(x, y, z), z^{-1} E(x, y) \rangle$ is `ACTrivial` in $F_3$
     (resp. `StablyACTrivial`) iff $\langle x, y \mid R_1(x, y, E), R_2(x, y, E) \rangle$ is
     1-stably `ACTrivial` (resp. `StablyACTrivial`).
   - Proves unconditionally that the Myasnikov-Myasnikov-Shpilrain presentation $P_{\mathrm{MMS}}(w)$
     is `ACTrivial` in $F_3$ for every Wada meridian generator $w \in \{x, y, z\}$, while proving
     the exact 1-stabilized reduction between $P_{\mathrm{MMS}}(x^{-1} y z)$ and the Shehper-Lisitsa
     two-generator presentation (`arXiv:2408.15332`, `arXiv:2501.18601`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section A: Canonical Two-Generator Frontier Families -/

/-- First generator `x` of `FreeGroup (Fin 2)`. -/
def genX : FreeGroup (Fin 2) :=
  FreeGroup.of 0

/-- Second generator `y` of `FreeGroup (Fin 2)`. -/
def genY : FreeGroup (Fin 2) :=
  FreeGroup.of 1

/-- Multiplicative commutator `[a, b] = a * b * a⁻¹ * b⁻¹` in any group. -/
def groupComm {G : Type*} [Group G] (a b : G) : G :=
  a * b * a⁻¹ * b⁻¹

/-- Left-normed triple commutator `[a, b, c] = [[a, b], c]` in any group. -/
def groupTripleComm {G : Type*} [Group G] (a b c : G) : G :=
  groupComm (groupComm a b) c

@[simp]
lemma groupComm_one_left {G : Type*} [Group G] (b : G) : groupComm (1 : G) b = 1 := by
  simp [groupComm]

@[simp]
lemma groupComm_one_right {G : Type*} [Group G] (a : G) : groupComm a (1 : G) = 1 := by
  simp [groupComm]

@[simp]
lemma map_groupComm {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (groupComm a b) = groupComm (f a) (f b) := by
  simp [groupComm]

@[simp]
lemma map_groupTripleComm {G H : Type*} [Group G] [Group H] (f : G →* H) (a b c : G) :
    f (groupTripleComm a b c) = groupTripleComm (f a) (f b) (f c) := by
  simp [groupTripleComm]

/-- **Akbulut-Kirby Presentation `AK(n)`** (S. Akbulut and R. Kirby, *Topology* 24, 1985):
`⟨x, y | x y x y⁻¹ x⁻¹ y⁻¹, xⁿ y⁻⁽ⁿ⁺¹⁾⟩`. -/
def akbulutKirbyPresentation (n : ℕ) : BalancedPresentation 2 :=
  ![genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹, genX ^ n * (genY ^ (n + 1))⁻¹]

/-- **Two-Generator Higman-Neumann Presentation `Higman₂(n, k)`**:
`⟨x, y | x⁻¹ yⁿ x y⁻⁽ⁿ⁺¹⁾, y⁻¹ xᵏ y x⁻⁽ᵏ⁺¹⁾⟩`. At `n = k = 2`, this is the classical length-14
benchmark `P₁ = ⟨x, y | x⁻¹ y² x y⁻³, y⁻¹ x² y x⁻³⟩`. -/
def higmanTwoGenPresentation (n k : ℕ) : BalancedPresentation 2 :=
  ![genX⁻¹ * genY ^ n * genX * (genY ^ (n + 1))⁻¹,
    genY⁻¹ * genX ^ k * genY * (genX ^ (k + 1))⁻¹]

/-- Length-14 Miller-Schupp benchmark `MS(3, y x² y) = ⟨x, y | x⁻¹ y³ x y⁻⁴, x⁻¹ y x² y⟩`. -/
def millerSchuppThreePos : BalancedPresentation 2 :=
  ![genX⁻¹ * genY ^ 3 * genX * (genY ^ 4)⁻¹, genX⁻¹ * genY * genX ^ 2 * genY]

/-- Length-14 Miller-Schupp benchmark `MS(3, y⁻¹ x² y⁻¹) = ⟨x, y | x⁻¹ y³ x y⁻⁴, x⁻¹ y⁻¹ x² y⁻¹⟩`. -/
def millerSchuppThreeNeg : BalancedPresentation 2 :=
  ![genX⁻¹ * genY ^ 3 * genX * (genY ^ 4)⁻¹, genX⁻¹ * genY⁻¹ * genX ^ 2 * genY⁻¹]

/-- Length-14 Miller-Schupp benchmark `MS(2, y x² y⁻¹ x⁻²) = ⟨x, y | x⁻¹ y² x y⁻³, x⁻¹ y x² y⁻¹ x⁻²⟩`. -/
def millerSchuppTwoAlt : BalancedPresentation 2 :=
  ![genX⁻¹ * genY ^ 2 * genX * (genY ^ 3)⁻¹, genX⁻¹ * genY * genX ^ 2 * genY⁻¹ * (genX ^ 2)⁻¹]

/-- Length-14 Miller-Schupp benchmark `MS(2, y x² y x⁻²) = ⟨x, y | x⁻¹ y² x y⁻³, x⁻¹ y x² y x⁻²⟩`. -/
def millerSchuppTwoPos : BalancedPresentation 2 :=
  ![genX⁻¹ * genY ^ 2 * genX * (genY ^ 3)⁻¹, genX⁻¹ * genY * genX ^ 2 * genY * (genX ^ 2)⁻¹]

/-- Length-14 Miller-Schupp benchmark `MS(2, x⁻² y⁻¹ x² y⁻¹) = ⟨x, y | x⁻¹ y² x y⁻³, x⁻³ y⁻¹ x² y⁻¹⟩`. -/
def millerSchuppTwoInv : BalancedPresentation 2 :=
  ![genX⁻¹ * genY ^ 2 * genX * (genY ^ 3)⁻¹, (genX ^ 3)⁻¹ * genY⁻¹ * genX ^ 2 * genY⁻¹]

/-- Every Akbulut-Kirby presentation `AK(n)` has abelianization determinant `-1`, passing the
`GL_2(ℤ)` unimodularity barrier. -/
theorem det_exponentMatrix_akbulutKirby (n : ℕ) :
    (exponentMatrix (akbulutKirbyPresentation n)).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [exponentMatrix, akbulutKirbyPresentation, Matrix.cons_val_zero, Matrix.cons_val_one,
    genX, genY, genExpSum_mul, genExpSum_inv, genExpSum_pow, genExpSum_of]
  norm_num

/-- Every two-generator Higman-Neumann presentation `Higman₂(n, k)` has abelianization
determinant `-1`. -/
theorem det_exponentMatrix_higmanTwoGen (n k : ℕ) :
    (exponentMatrix (higmanTwoGenPresentation n k)).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [exponentMatrix, higmanTwoGenPresentation, Matrix.cons_val_zero, Matrix.cons_val_one,
    genX, genY, genExpSum_mul, genExpSum_inv, genExpSum_pow, genExpSum_of]
  norm_num

/-! ### Section B: Group-Theoretic Triviality and Universal Quotient Collapse Barriers -/

lemma conj_pow_eq {G : Type*} [Group G] (z u : G) (m : ℕ) :
    (z * u * z⁻¹) ^ m = z * u ^ m * z⁻¹ := by
  induction m with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ, ih, pow_succ]
    simp [mul_assoc]

lemma conj_inv_pow_eq {G : Type*} [Group G] (z u : G) (m : ℕ) :
    (z⁻¹ * u * z) ^ m = z⁻¹ * u ^ m * z := by
  simpa using conj_pow_eq z⁻¹ u m

/-- In **every** group `G` and for **every** `n : ℕ`, the Akbulut-Kirby relations
`x * y * x = y * x * y` and `x ^ n = y ^ (n + 1)` force `x = 1 ∧ y = 1`. -/
theorem akbulutKirby_relations_trivial {G : Type*} [Group G] {x y : G} (n : ℕ)
    (hbraid : x * y * x = y * x * y) (hpow : x ^ n = y ^ (n + 1)) :
    x = 1 ∧ y = 1 := by
  have hy_conj : (x * y) * x * (x * y)⁻¹ = y := by
    calc
      (x * y) * x * (x * y)⁻¹ = (x * y * x) * y⁻¹ * x⁻¹ := by
        simp [mul_assoc, mul_inv_rev]
      _ = (y * x * y) * y⁻¹ * x⁻¹ := by rw [hbraid]
      _ = y := by simp [mul_assoc]
  have hyn : y ^ n = y ^ (n + 1) := by
    calc
      y ^ n = ((x * y) * x * (x * y)⁻¹) ^ n := congrArg (· ^ n) hy_conj.symm
      _ = (x * y) * x ^ n * (x * y)⁻¹ := conj_pow_eq (x * y) x n
      _ = (x * y) * y ^ (n + 1) * (x * y)⁻¹ := by rw [hpow]
      _ = x * (y * y ^ (n + 1) * y⁻¹) * x⁻¹ := by simp [mul_assoc, mul_inv_rev]
      _ = x * y ^ (n + 1) * x⁻¹ := by
        rw [← pow_succ', pow_succ y (n + 1), mul_inv_cancel_right]
      _ = x * x ^ n * x⁻¹ := by rw [← hpow]
      _ = x ^ n := by rw [← pow_succ', pow_succ x n, mul_inv_cancel_right]
      _ = y ^ (n + 1) := hpow
  have hy_one : y = 1 := by
    have hmul : y ^ n * 1 = y ^ n * y := by
      rw [mul_one, ← pow_succ]
      exact hyn
    exact (mul_left_cancel hmul).symm
  have hx_one : x = 1 := by
    rw [hy_one] at hbraid
    simp only [mul_one, one_mul] at hbraid
    have hmul : x * x = x * 1 := by simpa using hbraid
    exact mul_left_cancel hmul
  exact ⟨hx_one, hy_one⟩

/-- **Unconditional Group-Theoretic Triviality of `AK(n)` for all `n : ℕ`**:
Every Akbulut-Kirby presentation `akbulutKirbyPresentation n` presents the trivial group. -/
theorem akbulutKirby_presents_trivial_group (n : ℕ) :
    PresentsTrivialGroup (akbulutKirbyPresentation n) := by
  intro G _ φ hrel w
  let x : G := φ genX
  let y : G := φ genY
  have hrA : φ (akbulutKirbyPresentation n 0) = 1 := hrel 0
  have hrB : φ (akbulutKirbyPresentation n 1) = 1 := hrel 1
  dsimp only [akbulutKirbyPresentation, Matrix.cons_val_zero, Matrix.cons_val_one] at hrA hrB
  simp only [map_mul, map_inv, map_pow] at hrA hrB
  change x * y * x * y⁻¹ * x⁻¹ * y⁻¹ = 1 at hrA
  change x ^ n * (y ^ (n + 1))⁻¹ = 1 at hrB
  have hbraid : x * y * x = y * x * y := by
    have h1 : x * y * x * (y * x * y)⁻¹ = 1 := by
      simpa [mul_assoc, mul_inv_rev] using hrA
    exact mul_inv_eq_one.mp h1
  have hpow : x ^ n = y ^ (n + 1) := mul_inv_eq_one.mp hrB
  obtain ⟨hx, hy⟩ := akbulutKirby_relations_trivial n hbraid hpow
  have hEq : φ = 1 := by
    apply FreeGroup.lift.symm.injective
    ext i
    fin_cases i
    · exact hx
    · exact hy
  rw [hEq]
  rfl

lemma iter_baumslag_solitar_pow {G : Type*} [Group G] {a b : G} {p q : ℕ}
    (h : a⁻¹ * b ^ p * a = b ^ q) :
    ∀ m : ℕ, (a ^ m)⁻¹ * b ^ (p ^ m) * a ^ m = b ^ (q ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := iter_baumslag_solitar_pow h m
    calc
      (a ^ (m + 1))⁻¹ * b ^ (p ^ (m + 1)) * a ^ (m + 1)
          = (a ^ m)⁻¹ * (a⁻¹ * (b ^ p) ^ (p ^ m) * a) * a ^ m := by
            rw [pow_succ' a m, mul_inv_rev, pow_succ' p m, pow_mul]
            simp [mul_assoc]
      _ = (a ^ m)⁻¹ * (a⁻¹ * b ^ p * a) ^ (p ^ m) * a ^ m := by
            rw [conj_inv_pow_eq a (b ^ p) (p ^ m)]
      _ = (a ^ m)⁻¹ * (b ^ (p ^ m)) ^ q * a ^ m := by
            rw [h, ← pow_mul, mul_comm q (p ^ m), pow_mul]
      _ = ((a ^ m)⁻¹ * b ^ (p ^ m) * a ^ m) ^ q := by
            rw [conj_inv_pow_eq (a ^ m) (b ^ (p ^ m)) q]
      _ = b ^ (q ^ (m + 1)) := by
            rw [ih, ← pow_mul, pow_succ q m]

/-- In **every** group `G` and for **all** `n, k ≥ 1`, the two-generator Higman-Neumann relations
`x⁻¹ * y ^ n * x = y ^ (n + 1)` and `y⁻¹ * x ^ k * y = x ^ (k + 1)` force `x = 1 ∧ y = 1`. -/
theorem higmanTwoGen_relations_trivial {G : Type*} [Group G] {x y : G} {n k : ℕ}
    (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (hxy : x⁻¹ * y ^ n * x = y ^ (n + 1)) (hyx : y⁻¹ * x ^ k * y = x ^ (k + 1)) :
    x = 1 ∧ y = 1 := by
  have hiter : (x ^ k)⁻¹ * y ^ (n ^ k) * x ^ k = y ^ ((n + 1) ^ k) :=
    iter_baumslag_solitar_pow hxy k
  have hy_comm_pow : ∀ m : ℕ, y⁻¹ * y ^ m * y = y ^ m := by
    intro m
    rw [mul_assoc, ← pow_succ, pow_succ', inv_mul_cancel_left]
  have hconj_y :
      (x ^ (k + 1))⁻¹ * y ^ (n ^ k) * x ^ (k + 1) = (x ^ k)⁻¹ * y ^ (n ^ k) * x ^ k := by
    have hlhs :
        y⁻¹ * ((x ^ k)⁻¹ * y ^ (n ^ k) * x ^ k) * y =
          (y⁻¹ * x ^ k * y)⁻¹ * (y⁻¹ * y ^ (n ^ k) * y) * (y⁻¹ * x ^ k * y) := by
      simp [mul_assoc]
    rw [hiter, hy_comm_pow, hyx, hy_comm_pow] at hlhs
    exact hlhs.symm.trans hiter.symm
  have hfix : x⁻¹ * y ^ (n ^ k) * x = y ^ (n ^ k) := by
    rw [pow_succ' x k, mul_inv_rev] at hconj_y
    calc
      x⁻¹ * y ^ (n ^ k) * x
          = x ^ k * ((x ^ k)⁻¹ * (x⁻¹ * y ^ (n ^ k) * x) * x ^ k) * (x ^ k)⁻¹ := by
            simp [mul_assoc]
      _ = x ^ k * ((x ^ k)⁻¹ * y ^ (n ^ k) * x ^ k) * (x ^ k)⁻¹ := by
            have hassoc :
                (x ^ k)⁻¹ * (x⁻¹ * y ^ (n ^ k) * x) * x ^ k =
                  ((x ^ k)⁻¹ * x⁻¹) * y ^ (n ^ k) * (x * x ^ k) := by
              simp [mul_assoc]
            rw [hassoc, hconj_y]
      _ = y ^ (n ^ k) := by simp [mul_assoc]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hyd_tors : y ^ (n ^ d) = 1 := by
    have hexpand :
        x⁻¹ * y ^ (n ^ (d + 1)) * x = y ^ (n ^ (d + 1)) * y ^ (n ^ d) := by
      calc
        x⁻¹ * y ^ (n ^ (d + 1)) * x
            = x⁻¹ * (y ^ n) ^ (n ^ d) * x := by rw [pow_succ' n d, pow_mul]
        _ = (x⁻¹ * y ^ n * x) ^ (n ^ d) := (conj_inv_pow_eq x (y ^ n) (n ^ d)).symm
        _ = (y ^ (n + 1)) ^ (n ^ d) := by rw [hxy]
        _ = y ^ (n ^ (d + 1) + n ^ d) := by
              rw [← pow_mul, add_mul, one_mul, pow_succ' n d]
        _ = y ^ (n ^ (d + 1)) * y ^ (n ^ d) := pow_add y _ _
    rw [hfix] at hexpand
    have hmul : y ^ (n ^ (d + 1)) * 1 = y ^ (n ^ (d + 1)) * y ^ (n ^ d) := by
      simpa using hexpand
    exact (mul_left_cancel hmul).symm
  have hdesc : ∀ r : ℕ, y ^ (n ^ r) = 1 → y = 1 := by
    intro r
    induction r with
    | zero =>
      intro h0
      simpa using h0
    | succ r ih =>
      intro hr
      apply ih
      have hstep :
          (1 : G) = y ^ (n ^ (r + 1)) * y ^ (n ^ r) := by
        calc
          (1 : G) = x⁻¹ * 1 * x := by simp
          _ = x⁻¹ * y ^ (n ^ (r + 1)) * x := by rw [← hr]
          _ = x⁻¹ * (y ^ n) ^ (n ^ r) * x := by rw [pow_succ' n r, pow_mul]
          _ = (x⁻¹ * y ^ n * x) ^ (n ^ r) := (conj_inv_pow_eq x (y ^ n) (n ^ r)).symm
          _ = (y ^ (n + 1)) ^ (n ^ r) := by rw [hxy]
          _ = y ^ (n ^ (r + 1) + n ^ r) := by
                rw [← pow_mul, add_mul, one_mul, pow_succ' n r]
          _ = y ^ (n ^ (r + 1)) * y ^ (n ^ r) := pow_add y _ _
      rw [hr, one_mul] at hstep
      exact hstep.symm
  have hy_one : y = 1 := hdesc d hyd_tors
  have hx_one : x = 1 := by
    rw [hy_one] at hyx
    simp only [inv_one, one_mul, mul_one] at hyx
    have hmul : x ^ (d + 1) * 1 = x ^ (d + 1) * x := by
      rw [mul_one, ← pow_succ]
      exact hyx
    exact (mul_left_cancel hmul).symm
  exact ⟨hx_one, hy_one⟩

/-- **Unconditional Group-Theoretic Triviality of `Higman₂(n, k)` for all `n, k ≥ 1`**
(including the classical length-14 benchmark `P₁` at `n = k = 2`). -/
theorem higmanTwoGen_presents_trivial_group {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    PresentsTrivialGroup (higmanTwoGenPresentation n k) := by
  intro G _ φ hrel w
  let x : G := φ genX
  let y : G := φ genY
  have hrA : φ (higmanTwoGenPresentation n k 0) = 1 := hrel 0
  have hrB : φ (higmanTwoGenPresentation n k 1) = 1 := hrel 1
  dsimp only [higmanTwoGenPresentation, Matrix.cons_val_zero, Matrix.cons_val_one] at hrA hrB
  simp only [map_mul, map_inv, map_pow] at hrA hrB
  change x⁻¹ * y ^ n * x * (y ^ (n + 1))⁻¹ = 1 at hrA
  change y⁻¹ * x ^ k * y * (x ^ (k + 1))⁻¹ = 1 at hrB
  obtain ⟨hx, hy⟩ :=
    higmanTwoGen_relations_trivial hn hk (mul_inv_eq_one.mp hrA) (mul_inv_eq_one.mp hrB)
  have hEq : φ = 1 := by
    apply FreeGroup.lift.symm.injective
    ext i
    fin_cases i
    · exact hx
    · exact hy
  rw [hEq]
  rfl

/-- Group-theoretic triviality of the positive-twist relations `x⁻¹ * y ^ 2 * x = y ^ 3` and
`y * x ^ 2 * y = x ^ 3` underlying `MS(2, y x² y x⁻²)`. -/
theorem millerSchuppTwoPos_relations_trivial {G : Type*} [Group G] {x y : G}
    (hxy : x⁻¹ * y ^ 2 * x = y ^ 3) (hyx : y * x ^ 2 * y = x ^ 3) :
    x = 1 ∧ y = 1 := by
  have hx2y4 : (x ^ 2)⁻¹ * y ^ 4 * x ^ 2 = y ^ 9 := by
    simpa using iter_baumslag_solitar_pow hxy 2
  have hx2y : x ^ 2 * y = y⁻¹ * x ^ 3 := by
    calc
      x ^ 2 * y = y⁻¹ * (y * x ^ 2 * y) := by simp [mul_assoc]
      _ = y⁻¹ * x ^ 3 := by rw [hyx]
  have hy_inv_x2_inv : y⁻¹ * (x ^ 2)⁻¹ = (x ^ 3)⁻¹ * y := by
    have hmul : (x ^ 3)⁻¹ * y * x ^ 2 = y⁻¹ := by
      calc
        (x ^ 3)⁻¹ * y * x ^ 2 = (x ^ 3)⁻¹ * (y * x ^ 2 * y) * y⁻¹ := by simp [mul_assoc]
        _ = (x ^ 3)⁻¹ * x ^ 3 * y⁻¹ := by rw [hyx]
        _ = y⁻¹ := by simp
    calc
      y⁻¹ * (x ^ 2)⁻¹ = ((x ^ 3)⁻¹ * y * x ^ 2) * (x ^ 2)⁻¹ := by rw [hmul]
      _ = (x ^ 3)⁻¹ * y := by simp [mul_assoc]
  have hy_comm_pow : ∀ m : ℕ, y⁻¹ * y ^ m * y = y ^ m := by
    intro m
    rw [mul_assoc, ← pow_succ, pow_succ', inv_mul_cancel_left]
  have hy_comm_pow' : ∀ m : ℕ, y * y ^ m * y⁻¹ = y ^ m := by
    intro m
    rw [← pow_succ', pow_succ, mul_inv_cancel_right]
  have hconj : (x ^ 3)⁻¹ * y ^ 4 * x ^ 3 = (x ^ 2)⁻¹ * y ^ 4 * x ^ 2 := by
    calc
      (x ^ 3)⁻¹ * y ^ 4 * x ^ 3
          = ((x ^ 3)⁻¹ * y) * y ^ 4 * (y⁻¹ * x ^ 3) := by
            have : ((x ^ 3)⁻¹ * y) * y ^ 4 * (y⁻¹ * x ^ 3) =
                (x ^ 3)⁻¹ * (y * y ^ 4 * y⁻¹) * x ^ 3 := by simp [mul_assoc]
            rw [this, hy_comm_pow']
      _ = (y⁻¹ * (x ^ 2)⁻¹) * y ^ 4 * (x ^ 2 * y) := by rw [← hy_inv_x2_inv, ← hx2y]
      _ = y⁻¹ * ((x ^ 2)⁻¹ * y ^ 4 * x ^ 2) * y := by simp [mul_assoc]
      _ = y ^ 9 := by rw [hx2y4, hy_comm_pow]
      _ = (x ^ 2)⁻¹ * y ^ 4 * x ^ 2 := hx2y4.symm
  have hfix4 : x⁻¹ * y ^ 4 * x = y ^ 4 := by
    rw [pow_succ' x 2, mul_inv_rev] at hconj
    calc
      x⁻¹ * y ^ 4 * x
          = x ^ 2 * ((x ^ 2)⁻¹ * (x⁻¹ * y ^ 4 * x) * x ^ 2) * (x ^ 2)⁻¹ := by simp [mul_assoc]
      _ = x ^ 2 * ((x ^ 2)⁻¹ * y ^ 4 * x ^ 2) * (x ^ 2)⁻¹ := by
            have hassoc :
                (x ^ 2)⁻¹ * (x⁻¹ * y ^ 4 * x) * x ^ 2 =
                  ((x ^ 2)⁻¹ * x⁻¹) * y ^ 4 * (x * x ^ 2) := by simp [mul_assoc]
            rw [hassoc, hconj]
      _ = y ^ 4 := by simp [mul_assoc]
  have hy6_eq_y4 : y ^ 4 * y ^ 2 = y ^ 4 * 1 := by
    have h6 : x⁻¹ * y ^ 4 * x = y ^ 6 := by
      calc
        x⁻¹ * y ^ 4 * x = x⁻¹ * (y ^ 2) ^ 2 * x := by norm_num [← pow_mul]
        _ = (x⁻¹ * y ^ 2 * x) ^ 2 := (conj_inv_pow_eq x (y ^ 2) 2).symm
        _ = (y ^ 3) ^ 2 := by rw [hxy]
        _ = y ^ 6 := by norm_num [← pow_mul]
    rw [hfix4] at h6
    have hsplit : y ^ 6 = y ^ 4 * y ^ 2 := by norm_num [← pow_add]
    rw [mul_one, ← hsplit]
    exact h6.symm
  have hy2 : y ^ 2 = 1 := mul_left_cancel hy6_eq_y4
  have hy_one : y = 1 := by
    have hy3 : y ^ 3 = 1 := by
      rw [← hxy, hy2]
      simp
    have hsplit : y ^ 3 = y ^ 2 * y := pow_succ y 2
    rw [hsplit, hy2, one_mul] at hy3
    exact hy3
  have hx_one : x = 1 := by
    rw [hy_one] at hyx
    simp only [one_mul, mul_one] at hyx
    have hmul : x ^ 2 * 1 = x ^ 2 * x := by
      rw [mul_one, ← pow_succ]
      exact hyx
    exact (mul_left_cancel hmul).symm
  exact ⟨hx_one, hy_one⟩

/-- **Unconditional Group-Theoretic Triviality of `MS(2, y x² y x⁻²)`**. -/
theorem millerSchuppTwoPos_presents_trivial_group :
    PresentsTrivialGroup millerSchuppTwoPos := by
  intro G _ φ hrel w
  let x : G := φ genX
  let y : G := φ genY
  have hrA : φ (millerSchuppTwoPos 0) = 1 := hrel 0
  have hrB : φ (millerSchuppTwoPos 1) = 1 := hrel 1
  dsimp only [millerSchuppTwoPos, Matrix.cons_val_zero, Matrix.cons_val_one] at hrA hrB
  simp only [map_mul, map_inv, map_pow] at hrA hrB
  change x⁻¹ * y ^ 2 * x * (y ^ 3)⁻¹ = 1 at hrA
  change x⁻¹ * y * x ^ 2 * y * (x ^ 2)⁻¹ = 1 at hrB
  have hxy : x⁻¹ * y ^ 2 * x = y ^ 3 := mul_inv_eq_one.mp hrA
  have hyx : y * x ^ 2 * y = x ^ 3 := by
    have h1 : x⁻¹ * y * x ^ 2 * y = x ^ 2 := mul_inv_eq_one.mp hrB
    calc
      y * x ^ 2 * y = x * (x⁻¹ * y * x ^ 2 * y) := by simp [mul_assoc]
      _ = x * x ^ 2 := by rw [h1]
      _ = x ^ 3 := (pow_succ' x 2).symm
  obtain ⟨hx, hy⟩ := millerSchuppTwoPos_relations_trivial hxy hyx
  have hEq : φ = 1 := by
    apply FreeGroup.lift.symm.injective
    ext i
    fin_cases i
    · exact hx
    · exact hy
  rw [hEq]
  rfl

/-- **Universal Quotient and Representation-Variety Collapse Barrier**:
Whenever `P : BalancedPresentation r` satisfies `PresentsTrivialGroup P`, for **every** target
group `H` (finite, nilpotent/Magnus lower-central-series quotient, solvable, or linear), the set of
group homomorphisms `FreeGroup (Fin r) →* H` vanishing on `P` collapses to `{1}`, matching
`trivialPresentation r` identically. -/
theorem universal_quotient_representation_collapse {r : ℕ} {P : BalancedPresentation r}
    (hP : PresentsTrivialGroup P) (H : Type) [Group H] :
    {φ : FreeGroup (Fin r) →* H | ∀ i : Fin r, φ (P i) = 1} = {(1 : FreeGroup (Fin r) →* H)} ∧
    {φ : FreeGroup (Fin r) →* H | ∀ i : Fin r, φ (P i) = 1} =
      {φ : FreeGroup (Fin r) →* H | ∀ i : Fin r, φ (trivialPresentation r i) = 1} := by
  have hSetP :
      {φ : FreeGroup (Fin r) →* H | ∀ i : Fin r, φ (P i) = 1} = {(1 : FreeGroup (Fin r) →* H)} := by
    ext φ
    simp only [Set.mem_singleton_iff]
    change (∀ i : Fin r, φ (P i) = 1) ↔ φ = 1
    constructor
    · intro hrel
      ext j
      exact hP φ hrel (FreeGroup.of j)
    · intro hEq i
      rw [hEq]
      rfl
  have hSetTriv :
      {φ : FreeGroup (Fin r) →* H | ∀ i : Fin r, φ (trivialPresentation r i) = 1} =
        {(1 : FreeGroup (Fin r) →* H)} := by
    ext φ
    simp only [Set.mem_singleton_iff]
    change (∀ i : Fin r, φ (trivialPresentation r i) = 1) ↔ φ = 1
    constructor
    · intro hrel
      ext j
      exact presentsTrivialGroup_trivial r φ hrel (FreeGroup.of j)
    · intro hEq i
      rw [hEq]
      rfl
  exact ⟨hSetP, hSetP.trans hSetTriv.symm⟩

/-- Quotient and representation-variety collapse barrier for the entire Akbulut-Kirby family `AK(n)`:
for every `n : ℕ` (including the open candidates `n ≥ 3`) and every target group `H`,
`Hom(AK(n), H) = {1} = Hom(trivialPresentation 2, H)`. -/
theorem akbulutKirby_quotient_collapse_barrier (n : ℕ) (H : Type) [Group H] :
    {φ : FreeGroup (Fin 2) →* H | ∀ i : Fin 2, φ (akbulutKirbyPresentation n i) = 1} =
      {(1 : FreeGroup (Fin 2) →* H)} ∧
    {φ : FreeGroup (Fin 2) →* H | ∀ i : Fin 2, φ (akbulutKirbyPresentation n i) = 1} =
      {φ : FreeGroup (Fin 2) →* H | ∀ i : Fin 2, φ (trivialPresentation 2 i) = 1} :=
  universal_quotient_representation_collapse (akbulutKirby_presents_trivial_group n) H

/-! ### Section C: Endomorphism Functoriality, Trivial-Generator Elimination, and the Wada-MMS Meridian Theorem -/

/-- Every monoid endomorphism `φ : FreeGroup (Fin r) →* FreeGroup (Fin r)` preserves `ACEquiv`
componentwise (`P ~_{AC} Q → (φ ∘ P) ~_{AC} (φ ∘ Q)`). -/
theorem acEquiv_comp_monoidHom {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    {P Q : BalancedPresentation r} (h : ACEquiv P Q) :
    ACEquiv (fun i => φ (P i)) (fun i => φ (Q i)) := by
  have hStep : ∀ {A B : BalancedPresentation r}, ACStep A B →
      ACEquiv (fun i => φ (A i)) (fun i => φ (B i)) := by
    intro A B hs
    cases hs with
    | invert i =>
      have h1 := ACEquiv.single (ACStep.invert (fun m => φ (A m)) i)
      have hEq :
          updateRelator (fun m => φ (A m)) i (φ (A i))⁻¹ =
            (fun m => φ (updateRelator A i (A i)⁻¹ m)) := by
        funext m
        by_cases hm : m = i
        · subst hm; simp [updateRelator]
        · simp [updateRelator, hm]
      rwa [hEq] at h1
    | mulRight i j hij =>
      have h1 := ACEquiv.single (ACStep.mulRight (fun m => φ (A m)) i j hij)
      have hEq :
          updateRelator (fun m => φ (A m)) i (φ (A i) * φ (A j)) =
            (fun m => φ (updateRelator A i (A i * A j) m)) := by
        funext m
        by_cases hm : m = i
        · subst hm; simp [updateRelator]
        · simp [updateRelator, hm]
      rwa [hEq] at h1
    | conjGen i k sgn =>
      have h1 := acEquiv_conjWord (fun m => φ (A m)) i (φ (signedGen k sgn))
      have hinv : (φ (signedGen k sgn))⁻¹ = φ (signedGen k (!sgn)) := by
        rw [← map_inv, signedGen_inv]
      have hEq :
          updateRelator (fun m => φ (A m)) i
              (φ (signedGen k sgn) * φ (A i) * (φ (signedGen k sgn))⁻¹) =
            (fun m => φ (updateRelator A i (signedGen k sgn * A i * (signedGen k sgn)⁻¹) m)) := by
        funext m
        by_cases hm : m = i
        · subst hm; simp [updateRelator, hinv]
        · simp [updateRelator, hm]
      rwa [hEq] at h1
  induction h with
  | refl P => exact ACEquiv.refl _
  | step hs _ ih => exact (hStep hs).trans ih

/-- Endomorphism setting generator `k : Fin r` to `1` and fixing all other generators. -/
def killGenHom {r : ℕ} (k : Fin r) : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
  FreeGroup.lift (fun j => if j = k then 1 else FreeGroup.of j)

lemma killGenHom_signedGen_same {r : ℕ} (k : Fin r) (sgn : Bool) :
    killGenHom k (signedGen k sgn) = 1 := by
  cases sgn <;> simp [killGenHom, signedGen]

lemma killGenHom_signedGen_ne {r : ℕ} {k j : Fin r} (h : j ≠ k) (sgn : Bool) :
    killGenHom k (signedGen j sgn) = signedGen j sgn := by
  cases sgn <;> simp [killGenHom, signedGen, h]

/-- Single-occurrence elimination of a trivial generator: if slot `s` holds `FreeGroup.of k`
and `i ≠ s`, then `u * x_k^{±1} * v` in slot `i` is `ACEquiv` to `u * v`. -/
lemma acEquiv_elim_single_signedGen {r : ℕ} (Q : BalancedPresentation r) {i s k : Fin r}
    (his : i ≠ s) (hs : Q s = FreeGroup.of k) (sgn : Bool) (u v : FreeGroup (Fin r))
    (hi : Q i = u * signedGen k sgn * v) :
    ACEquiv Q (updateRelator Q i (u * v)) := by
  cases sgn
  · -- `sgn = false`: `Q i = u * (FreeGroup.of k)⁻¹ * v`
    let QA := updateRelator Q i ((FreeGroup.of k * u⁻¹) * Q i * (FreeGroup.of k * u⁻¹)⁻¹)
    let QB := updateRelator QA i (QA i * QA s)
    let QC := updateRelator QB i (u * QB i * u⁻¹)
    have hA : ACEquiv Q QA := acEquiv_conjWord Q i (FreeGroup.of k * u⁻¹)
    have hB : ACEquiv QA QB := ACEquiv.single (ACStep.mulRight QA i s his)
    have hC : ACEquiv QB QC := acEquiv_conjWord QB i u
    have hQAi : QA i = v * u * (FreeGroup.of k)⁻¹ := by
      dsimp only [QA]
      rw [updateRelator_same, hi]
      simp [signedGen, mul_assoc, mul_inv_rev]
    have hQAs : QA s = FreeGroup.of k := by
      dsimp only [QA]
      rw [updateRelator_other _ _ his.symm, hs]
    have hQBi : QB i = v * u := by
      dsimp only [QB]
      rw [updateRelator_same, hQAi, hQAs]
      simp [mul_assoc]
    have hQCi : QC i = u * v := by
      dsimp only [QC]
      rw [updateRelator_same, hQBi]
      simp [mul_assoc]
    have hEq : QC = updateRelator Q i (u * v) := by
      funext m
      by_cases hm : m = i
      · subst hm; rw [hQCi, updateRelator_same]
      · dsimp only [QC, QB, QA]; simp [updateRelator_other, hm]
    rw [← hEq]
    exact hA.trans (hB.trans hC)
  · -- `sgn = true`: `Q i = u * FreeGroup.of k * v`
    let QA := updateRelator Q i (((FreeGroup.of k)⁻¹ * u⁻¹) * Q i * ((FreeGroup.of k)⁻¹ * u⁻¹)⁻¹)
    let QB := updateRelator QA i (QA i * (QA s)⁻¹)
    let QC := updateRelator QB i (u * QB i * u⁻¹)
    have hA : ACEquiv Q QA := acEquiv_conjWord Q i ((FreeGroup.of k)⁻¹ * u⁻¹)
    have hB : ACEquiv QA QB := acEquiv_mulRightInv QA his
    have hC : ACEquiv QB QC := acEquiv_conjWord QB i u
    have hQAi : QA i = v * u * FreeGroup.of k := by
      dsimp only [QA]
      rw [updateRelator_same, hi]
      simp [signedGen, mul_assoc, mul_inv_rev]
    have hQAs : QA s = FreeGroup.of k := by
      dsimp only [QA]
      rw [updateRelator_other _ _ his.symm, hs]
    have hQBi : QB i = v * u := by
      dsimp only [QB]
      rw [updateRelator_same, hQAi, hQAs]
      simp [mul_assoc]
    have hQCi : QC i = u * v := by
      dsimp only [QC]
      rw [updateRelator_same, hQBi]
      simp [mul_assoc]
    have hEq : QC = updateRelator Q i (u * v) := by
      funext m
      by_cases hm : m = i
      · subst hm; rw [hQCi, updateRelator_same]
      · dsimp only [QC, QB, QA]; simp [updateRelator_other, hm]
    rw [← hEq]
    exact hA.trans (hB.trans hC)

/-- **Structural Trivial-Generator Elimination**:
Whenever slot `s` of `P` equals `FreeGroup.of k` and `i ≠ s`, replacing relator `P i` by
`killGenHom k (P i)` (erasing all occurrences of `x_k` and `x_k⁻¹`) is a valid `ACEquiv`. -/
theorem acEquiv_eliminate_trivial_generator {r : ℕ} (P : BalancedPresentation r)
    {i s k : Fin r} (his : i ≠ s) (hs : P s = FreeGroup.of k) :
    ACEquiv P (updateRelator P i (killGenHom k (P i))) := by
  have hList : ∀ L : List (Fin r × Bool),
      ∀ (Q : BalancedPresentation r) (u : FreeGroup (Fin r)),
        Q s = FreeGroup.of k → Q i = u * FreeGroup.mk L →
        ACEquiv Q (updateRelator Q i (u * killGenHom k (FreeGroup.mk L))) := by
    intro L
    induction L with
    | nil =>
      intro Q u _ hQi
      have hOne : FreeGroup.mk ([] : List (Fin r × Bool)) = 1 := FreeGroup.one_eq_mk.symm
      rw [hOne, mul_one] at hQi
      rw [hOne, map_one, mul_one, ← hQi, updateRelator_noop]
      exact ACEquiv.refl Q
    | cons hd tl ih =>
      intro Q u hQs hQi
      have hmk : FreeGroup.mk (hd :: tl) = signedGen hd.1 hd.2 * FreeGroup.mk tl := by
        have hhd : signedGen hd.1 hd.2 = FreeGroup.mk [hd] := by
          rcases hd with ⟨j, b⟩
          cases b <;> rfl
        rw [hhd, FreeGroup.mul_mk]
        rfl
      by_cases hjk : hd.1 = k
      · subst hjk
        have hQi' : Q i = u * signedGen hd.1 hd.2 * FreeGroup.mk tl := by
          rw [hQi, hmk, mul_assoc]
        let QA := updateRelator Q i (u * FreeGroup.mk tl)
        have hStep : ACEquiv Q QA :=
          acEquiv_elim_single_signedGen Q his hQs hd.2 u (FreeGroup.mk tl) hQi'
        have hQAs : QA s = FreeGroup.of hd.1 := by
          dsimp only [QA]
          rw [updateRelator_other _ _ his.symm, hQs]
        have hTail := ih QA u hQAs (updateRelator_same Q i _)
        have hEq :
            updateRelator QA i (u * killGenHom hd.1 (FreeGroup.mk tl)) =
              updateRelator Q i (u * killGenHom hd.1 (FreeGroup.mk (hd :: tl))) := by
          dsimp only [QA]
          rw [updateRelator_twice, hmk, map_mul, killGenHom_signedGen_same, one_mul]
        rw [hEq] at hTail
        exact hStep.trans hTail
      · have hQi' : Q i = (u * signedGen hd.1 hd.2) * FreeGroup.mk tl := by
          rw [hQi, hmk, mul_assoc]
        have hTail := ih Q (u * signedGen hd.1 hd.2) hQs hQi'
        have hEq :
            updateRelator Q i ((u * signedGen hd.1 hd.2) * killGenHom k (FreeGroup.mk tl)) =
              updateRelator Q i (u * killGenHom k (FreeGroup.mk (hd :: tl))) := by
          rw [hmk, map_mul, killGenHom_signedGen_ne hjk, mul_assoc]
        rwa [hEq] at hTail
  obtain ⟨L, hL⟩ := Quot.exists_rep (P i)
  have hPi : P i = FreeGroup.mk L := hL.symm.trans FreeGroup.quot_mk_eq_mk
  have hRun := hList L P 1 hs (by rw [one_mul, hPi])
  rwa [one_mul, ← hPi] at hRun

/-- Homomorphism `FreeGroup (Fin (r + 1)) →* FreeGroup (Fin r)` substituting `E` for `Fin.last r`. -/
def substLastHom {r : ℕ} (E : FreeGroup (Fin r)) :
    FreeGroup (Fin (r + 1)) →* FreeGroup (Fin r) :=
  FreeGroup.lift (Fin.lastCases E FreeGroup.of)

/-- Endomorphism of `FreeGroup (Fin (r + 1))` replacing `Fin.last r` by `FreeGroup.map Fin.castSucc E`. -/
def substLastEndo {r : ℕ} (E : FreeGroup (Fin r)) :
    FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
  (FreeGroup.map Fin.castSucc).comp (substLastHom E)

lemma substLastEndo_signedGen_last {r : ℕ} (E : FreeGroup (Fin r)) (sgn : Bool) :
    substLastEndo E (signedGen (Fin.last r) sgn) =
      if sgn then FreeGroup.map Fin.castSucc E else (FreeGroup.map Fin.castSucc E)⁻¹ := by
  cases sgn <;> simp [substLastEndo, substLastHom, signedGen]

lemma substLastEndo_signedGen_castSucc {r : ℕ} (E : FreeGroup (Fin r)) (j : Fin r) (sgn : Bool) :
    substLastEndo E (signedGen j.castSucc sgn) = signedGen j.castSucc sgn := by
  cases sgn <;> simp [substLastEndo, substLastHom, signedGen, FreeGroup.map.of]

/-- Single-occurrence graph substitution: if `Q (Fin.last r) = z⁻¹ * E'` (`z = FreeGroup.of (Fin.last r)`,
`E' = FreeGroup.map Fin.castSucc E`), then `u * z^{±1} * v` in slot `i.castSucc` is `ACEquiv`
to `u * E'^{±1} * v`. -/
lemma acEquiv_subst_single_last {r : ℕ} (Q : BalancedPresentation (r + 1)) (i : Fin r)
    (E : FreeGroup (Fin r))
    (hlast : Q (Fin.last r) = (FreeGroup.of (Fin.last r))⁻¹ * FreeGroup.map Fin.castSucc E)
    (sgn : Bool) (u v : FreeGroup (Fin (r + 1)))
    (hi : Q i.castSucc = u * signedGen (Fin.last r) sgn * v) :
    ACEquiv Q
      (updateRelator Q i.castSucc
        (u * substLastEndo E (signedGen (Fin.last r) sgn) * v)) := by
  let z : FreeGroup (Fin (r + 1)) := FreeGroup.of (Fin.last r)
  let E' : FreeGroup (Fin (r + 1)) := FreeGroup.map Fin.castSucc E
  have hne : i.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i).ne
  cases sgn
  · -- `sgn = false`: `Q i.castSucc = u * z⁻¹ * v` -> `u * E'⁻¹ * v`
    let QA := updateRelator Q i.castSucc (u⁻¹ * Q i.castSucc * (u⁻¹)⁻¹)
    let QB := updateRelator QA (Fin.last r) (QA (Fin.last r))⁻¹
    let QC := updateRelator QB i.castSucc (QB (Fin.last r) * QB i.castSucc)
    let QD := updateRelator QC (Fin.last r) (QC (Fin.last r))⁻¹
    let QE := updateRelator QD i.castSucc (u * QD i.castSucc * u⁻¹)
    have hA : ACEquiv Q QA := acEquiv_conjWord Q i.castSucc u⁻¹
    have hB : ACEquiv QA QB := ACEquiv.single (ACStep.invert QA (Fin.last r))
    have hC : ACEquiv QB QC := acEquiv_mulLeft QB hne
    have hD : ACEquiv QC QD := ACEquiv.single (ACStep.invert QC (Fin.last r))
    have hE : ACEquiv QD QE := acEquiv_conjWord QD i.castSucc u
    have hQAi : QA i.castSucc = z⁻¹ * v * u := by
      dsimp only [QA]
      rw [updateRelator_same, hi]
      simp [z, signedGen, mul_assoc]
    have hQBlast : QB (Fin.last r) = E'⁻¹ * z := by
      dsimp only [QB, QA]
      rw [updateRelator_same, updateRelator_other _ _ hne.symm, hlast]
      simp [z, E', mul_inv_rev]
    have hQBi : QB i.castSucc = z⁻¹ * v * u := by
      dsimp only [QB]
      rw [updateRelator_other _ _ hne, hQAi]
    have hQCi : QC i.castSucc = E'⁻¹ * v * u := by
      dsimp only [QC]
      rw [updateRelator_same, hQBlast, hQBi]
      simp [mul_assoc]
    have hQDi : QD i.castSucc = E'⁻¹ * v * u := by
      dsimp only [QD]
      rw [updateRelator_other _ _ hne, hQCi]
    have hEq : QE = updateRelator Q i.castSucc
        (u * substLastEndo E (signedGen (Fin.last r) false) * v) := by
      funext m
      by_cases hm : m = i.castSucc
      · subst hm
        dsimp only [QE]
        rw [updateRelator_same, hQDi, updateRelator_same, substLastEndo_signedGen_last]
        simp [E', mul_assoc]
      · by_cases hml : m = Fin.last r
        · subst hml
          dsimp only [QE, QD, QC, QB, QA]
          rw [updateRelator_other _ _ hne.symm, updateRelator_same,
            updateRelator_other _ _ hne.symm, updateRelator_same, inv_inv,
            updateRelator_other _ _ hne.symm, updateRelator_other _ _ hne.symm]
        · dsimp only [QE, QD, QC, QB, QA]
          simp [updateRelator_other, hm, hml]
    rw [← hEq]
    exact hA.trans (hB.trans (hC.trans (hD.trans hE)))
  · -- `sgn = true`: `Q i.castSucc = u * z * v` -> `u * E' * v`
    let QA := updateRelator Q i.castSucc ((z⁻¹ * u⁻¹) * Q i.castSucc * (z⁻¹ * u⁻¹)⁻¹)
    let QB := updateRelator QA i.castSucc (QA i.castSucc * QA (Fin.last r))
    let QC := updateRelator QB i.castSucc (v⁻¹ * QB i.castSucc * (v⁻¹)⁻¹)
    have hA : ACEquiv Q QA := acEquiv_conjWord Q i.castSucc (z⁻¹ * u⁻¹)
    have hB : ACEquiv QA QB := ACEquiv.single (ACStep.mulRight QA i.castSucc (Fin.last r) hne)
    have hC : ACEquiv QB QC := acEquiv_conjWord QB i.castSucc v⁻¹
    have hQAi : QA i.castSucc = v * u * z := by
      dsimp only [QA]
      rw [updateRelator_same, hi]
      simp [z, signedGen, mul_assoc, mul_inv_rev]
    have hQAlast : QA (Fin.last r) = z⁻¹ * E' := by
      dsimp only [QA]
      rw [updateRelator_other _ _ hne.symm, hlast]
    have hQBi : QB i.castSucc = v * u * E' := by
      dsimp only [QB]
      rw [updateRelator_same, hQAi, hQAlast]
      simp [z, E', mul_assoc]
    have hQCi : QC i.castSucc = u * substLastEndo E (signedGen (Fin.last r) true) * v := by
      dsimp only [QC]
      rw [updateRelator_same, hQBi, substLastEndo_signedGen_last]
      simp [E', mul_assoc]
    have hEq : QC = updateRelator Q i.castSucc
        (u * substLastEndo E (signedGen (Fin.last r) true) * v) := by
      funext m
      by_cases hm : m = i.castSucc
      · subst hm; rw [hQCi, updateRelator_same]
      · dsimp only [QC, QB, QA]; simp [updateRelator_other, hm]
    rw [← hEq]
    exact hA.trans (hB.trans hC)

/-- **Structural Graph-Relator Substitution**:
Whenever `P (Fin.last r) = (FreeGroup.of (Fin.last r))⁻¹ * FreeGroup.map Fin.castSucc E`,
replacing `P i.castSucc` by `substLastEndo E (P i.castSucc)` is a valid `ACEquiv`. -/
theorem acEquiv_subst_last_generator {r : ℕ} (P : BalancedPresentation (r + 1)) (i : Fin r)
    (E : FreeGroup (Fin r))
    (hlast : P (Fin.last r) = (FreeGroup.of (Fin.last r))⁻¹ * FreeGroup.map Fin.castSucc E) :
    ACEquiv P (updateRelator P i.castSucc (substLastEndo E (P i.castSucc))) := by
  have hne : i.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i).ne
  have hList : ∀ L : List (Fin (r + 1) × Bool),
      ∀ (Q : BalancedPresentation (r + 1)) (u : FreeGroup (Fin (r + 1))),
        Q (Fin.last r) = (FreeGroup.of (Fin.last r))⁻¹ * FreeGroup.map Fin.castSucc E →
        Q i.castSucc = u * FreeGroup.mk L →
        ACEquiv Q (updateRelator Q i.castSucc (u * substLastEndo E (FreeGroup.mk L))) := by
    intro L
    induction L with
    | nil =>
      intro Q u _ hQi
      have hOne : FreeGroup.mk ([] : List (Fin (r + 1) × Bool)) = 1 := FreeGroup.one_eq_mk.symm
      rw [hOne, mul_one] at hQi
      rw [hOne, map_one, mul_one, ← hQi, updateRelator_noop]
      exact ACEquiv.refl Q
    | cons hd tl ih =>
      intro Q u hQl hQi
      rcases hd with ⟨hdIdx, hdSgn⟩
      have hmk : FreeGroup.mk ((hdIdx, hdSgn) :: tl) = signedGen hdIdx hdSgn * FreeGroup.mk tl := by
        have hhd : signedGen hdIdx hdSgn = FreeGroup.mk [(hdIdx, hdSgn)] := by
          cases hdSgn <;> rfl
        rw [hhd, FreeGroup.mul_mk]
        rfl
      rw [hmk] at hQi ⊢
      revert hQi
      refine Fin.lastCases ?_ ?_ hdIdx
      · -- `hdIdx = Fin.last r`
        intro hQi
        have hQi' : Q i.castSucc = u * signedGen (Fin.last r) hdSgn * FreeGroup.mk tl := by
          rw [hQi, mul_assoc]
        let QA := updateRelator Q i.castSucc
          (u * substLastEndo E (signedGen (Fin.last r) hdSgn) * FreeGroup.mk tl)
        have hStep : ACEquiv Q QA :=
          acEquiv_subst_single_last Q i E hQl hdSgn u (FreeGroup.mk tl) hQi'
        have hQAl : QA (Fin.last r) =
            (FreeGroup.of (Fin.last r))⁻¹ * FreeGroup.map Fin.castSucc E := by
          dsimp only [QA]
          rw [updateRelator_other _ _ hne.symm, hQl]
        have hTail := ih QA (u * substLastEndo E (signedGen (Fin.last r) hdSgn))
          hQAl (updateRelator_same Q i.castSucc _)
        have hEq :
            updateRelator QA i.castSucc
                ((u * substLastEndo E (signedGen (Fin.last r) hdSgn)) *
                  substLastEndo E (FreeGroup.mk tl)) =
              updateRelator Q i.castSucc
                (u * substLastEndo E (signedGen (Fin.last r) hdSgn * FreeGroup.mk tl)) := by
          dsimp only [QA]
          rw [updateRelator_twice, map_mul, mul_assoc]
        rw [hEq] at hTail
        exact hStep.trans hTail
      · -- `hdIdx = j.castSucc`
        intro j hQi
        have hQi' : Q i.castSucc = (u * signedGen j.castSucc hdSgn) * FreeGroup.mk tl := by
          rw [hQi, mul_assoc]
        have hTail := ih Q (u * signedGen j.castSucc hdSgn) hQl hQi'
        have hEq :
            updateRelator Q i.castSucc
                ((u * signedGen j.castSucc hdSgn) * substLastEndo E (FreeGroup.mk tl)) =
              updateRelator Q i.castSucc
                (u * substLastEndo E (signedGen j.castSucc hdSgn * FreeGroup.mk tl)) := by
          rw [map_mul, substLastEndo_signedGen_castSucc, mul_assoc]
        rwa [hEq] at hTail
  obtain ⟨L, hL⟩ := Quot.exists_rep (P i.castSucc)
  have hPi : P i.castSucc = FreeGroup.mk L := hL.symm.trans FreeGroup.quot_mk_eq_mk
  have hRun := hList L P 1 hlast (by rw [one_mul, hPi])
  rwa [one_mul, ← hPi] at hRun

/-- Prefix cancellation on the last slot using trivial generators in slots `0, …, r - 1`. -/
lemma acEquiv_cancel_castSucc_prefix_at_last {r : ℕ} (w : FreeGroup (Fin r)) :
    ACEquiv
      (Fin.lastCases (FreeGroup.map Fin.castSucc w * FreeGroup.of (Fin.last r))
        (fun j : Fin r => FreeGroup.of j.castSucc))
      (trivialPresentation (r + 1)) := by
  have hList : ∀ L : List (Fin r × Bool),
      ACEquiv
        (Fin.lastCases (FreeGroup.map Fin.castSucc (FreeGroup.mk L) * FreeGroup.of (Fin.last r))
          (fun j : Fin r => FreeGroup.of j.castSucc))
        (trivialPresentation (r + 1)) := by
    intro L
    induction L with
    | nil =>
      have hEq :
          Fin.lastCases
              (FreeGroup.map Fin.castSucc (FreeGroup.mk ([] : List (Fin r × Bool))) *
                FreeGroup.of (Fin.last r))
              (fun j : Fin r => FreeGroup.of j.castSucc) =
            trivialPresentation (r + 1) := by
        funext m
        refine Fin.lastCases ?_ ?_ m
        · rw [← FreeGroup.one_eq_mk, map_one, one_mul]
          simp [trivialPresentation]
        · intro j
          simp [trivialPresentation]
      rw [hEq]
      exact ACEquiv.refl _
    | cons hd tl ih =>
      let T : BalancedPresentation (r + 1) :=
        Fin.lastCases
          (FreeGroup.map Fin.castSucc (FreeGroup.mk (hd :: tl)) * FreeGroup.of (Fin.last r))
          (fun j : Fin r => FreeGroup.of j.castSucc)
      have hmk :
          FreeGroup.map Fin.castSucc (FreeGroup.mk (hd :: tl)) =
            signedGen hd.1.castSucc hd.2 * FreeGroup.map Fin.castSucc (FreeGroup.mk tl) := by
        have hhd : FreeGroup.mk (hd :: tl) = signedGen hd.1 hd.2 * FreeGroup.mk tl := by
          have hsgn : signedGen hd.1 hd.2 = FreeGroup.mk [hd] := by
            rcases hd with ⟨j, b⟩
            cases b <;> rfl
          rw [hsgn, FreeGroup.mul_mk]
          rfl
        rw [hhd, map_mul]
        rcases hd with ⟨j, b⟩
        cases b <;> simp [signedGen, FreeGroup.map.of]
      have hne : Fin.last r ≠ hd.1.castSucc := (Fin.castSucc_lt_last hd.1).ne.symm
      have hTs : T hd.1.castSucc = FreeGroup.of hd.1.castSucc := by simp [T]
      have hTi : T (Fin.last r) =
          1 * signedGen hd.1.castSucc hd.2 *
            (FreeGroup.map Fin.castSucc (FreeGroup.mk tl) * FreeGroup.of (Fin.last r)) := by
        simp [T, hmk, mul_assoc]
      have hStep := acEquiv_elim_single_signedGen T hne hTs hd.2 1
        (FreeGroup.map Fin.castSucc (FreeGroup.mk tl) * FreeGroup.of (Fin.last r)) hTi
      have hEq :
          updateRelator T (Fin.last r)
              (1 * (FreeGroup.map Fin.castSucc (FreeGroup.mk tl) * FreeGroup.of (Fin.last r))) =
            Fin.lastCases
              (FreeGroup.map Fin.castSucc (FreeGroup.mk tl) * FreeGroup.of (Fin.last r))
              (fun j : Fin r => FreeGroup.of j.castSucc) := by
        funext m
        refine Fin.lastCases ?_ ?_ m
        · simp [T, updateRelator]
        · intro j
          rw [updateRelator_other _ _ (Fin.castSucc_lt_last j).ne]
          simp [T]
      rw [hEq] at hStep
      exact hStep.trans ih
  rcases w with ⟨L⟩
  rw [FreeGroup.quot_mk_eq_mk]
  exact hList L


/-! ### Section D: Destabilization Elimination and Graph-Stabilization Equivalence -/

lemma acStep_stabilize {r : ℕ} {P Q : BalancedPresentation r} (h : ACStep P Q) :
    ACStep (stabilizePresentation P) (stabilizePresentation Q) := by
  cases h with
  | invert i =>
    have hs := ACStep.invert (stabilizePresentation P) i.castSucc
    have hEq :
        updateRelator (stabilizePresentation P) i.castSucc
            (stabilizePresentation P i.castSucc)⁻¹ =
          stabilizePresentation (updateRelator P i (P i)⁻¹) := by
      funext m
      refine Fin.lastCases ?_ ?_ m
      · rw [updateRelator_other _ _ (Fin.castSucc_lt_last i).ne.symm]
        simp
      · intro j
        by_cases hj : j = i
        · subst hj
          simp [updateRelator]
        · have hne : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.not.mpr hj
          rw [updateRelator_other _ _ hne, stabilizePresentation_castSucc,
            stabilizePresentation_castSucc, updateRelator_other _ _ hj]
    rwa [hEq] at hs
  | mulRight i j hij =>
    have hs := ACStep.mulRight (stabilizePresentation P) i.castSucc j.castSucc
      (Fin.castSucc_inj.not.mpr hij)
    have hEq :
        updateRelator (stabilizePresentation P) i.castSucc
            (stabilizePresentation P i.castSucc * stabilizePresentation P j.castSucc) =
          stabilizePresentation (updateRelator P i (P i * P j)) := by
      funext m
      refine Fin.lastCases ?_ ?_ m
      · rw [updateRelator_other _ _ (Fin.castSucc_lt_last i).ne.symm]
        simp
      · intro l
        by_cases hl : l = i
        · subst hl
          simp [updateRelator]
        · have hne : l.castSucc ≠ i.castSucc := Fin.castSucc_inj.not.mpr hl
          rw [updateRelator_other _ _ hne, stabilizePresentation_castSucc,
            stabilizePresentation_castSucc, updateRelator_other _ _ hl]
    rwa [hEq] at hs
  | conjGen i k sgn =>
    have hs := ACStep.conjGen (stabilizePresentation P) i.castSucc k.castSucc sgn
    have hsgn : ∀ b : Bool, FreeGroup.map Fin.castSucc (signedGen k b) = signedGen k.castSucc b := by
      intro b
      cases b <;> simp [signedGen, FreeGroup.map.of]
    have hEq :
        updateRelator (stabilizePresentation P) i.castSucc
            (signedGen k.castSucc sgn * stabilizePresentation P i.castSucc *
              (signedGen k.castSucc sgn)⁻¹) =
          stabilizePresentation
            (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹)) := by
      funext m
      refine Fin.lastCases ?_ ?_ m
      · rw [updateRelator_other _ _ (Fin.castSucc_lt_last i).ne.symm]
        simp
      · intro l
        by_cases hl : l = i
        · subst hl
          simp [updateRelator, hsgn]
        · have hne : l.castSucc ≠ i.castSucc := Fin.castSucc_inj.not.mpr hl
          rw [updateRelator_other _ _ hne, stabilizePresentation_castSucc,
            stabilizePresentation_castSucc, updateRelator_other _ _ hl]
    rwa [hEq] at hs

/-- Unstabilized `ACEquiv` lifts functorially under `stabilizePresentation`. -/
theorem acEquiv_stabilize {r : ℕ} {P Q : BalancedPresentation r} (h : ACEquiv P Q) :
    ACEquiv (stabilizePresentation P) (stabilizePresentation Q) := by
  induction h with
  | refl _ => exact ACEquiv.refl _
  | step hs _ ih => exact ACEquiv.step (acStep_stabilize hs) ih

/-- Pure forward stabilization chain (`P ↦ stabilizePresentation (… (stabilizePresentation P))`)
without destabilizations. -/
inductive StabChain : ∀ {r m : ℕ}, BalancedPresentation r → BalancedPresentation m → Prop
  | refl {r : ℕ} (P : BalancedPresentation r) : StabChain P P
  | cons {r m : ℕ} {P : BalancedPresentation r} {R : BalancedPresentation m} :
      StabChain (stabilizePresentation P) R → StabChain P R

lemma StabChain.single {r : ℕ} (P : BalancedPresentation r) :
    StabChain P (stabilizePresentation P) :=
  StabChain.cons (StabChain.refl _)

lemma StabChain.trans {r s m : ℕ} {A : BalancedPresentation r} {B : BalancedPresentation s}
    {C : BalancedPresentation m} (hAB : StabChain A B) (hBC : StabChain B C) :
    StabChain A C := by
  induction hAB with
  | refl _ => exact hBC
  | cons _ ih => exact StabChain.cons (ih hBC)

lemma StabChain.toStableACEquiv {r m : ℕ} {P : BalancedPresentation r}
    {Q : BalancedPresentation m} (h : StabChain P Q) : StableACEquiv P Q := by
  induction h with
  | refl P => exact StableACEquiv.refl P
  | cons _ ih => exact (StableACEquiv.stab _).trans ih

lemma StabChain.diamond {r mA : ℕ} {P : BalancedPresentation r} {PA : BalancedPresentation mA}
    (hA : StabChain P PA) :
    ∀ {mB : ℕ} {PB : BalancedPresentation mB}, StabChain P PB →
      ∃ (m : ℕ) (PC : BalancedPresentation m), StabChain PA PC ∧ StabChain PB PC := by
  induction hA with
  | refl P =>
    intro mB PB hB
    exact ⟨mB, PB, hB, StabChain.refl PB⟩
  | cons hA' ih =>
    intro mB PB hB
    cases hB with
    | refl _ => exact ⟨_, _, StabChain.refl _, StabChain.cons hA'⟩
    | cons hB' => exact ih hB'

lemma acEquiv_of_stabChain {r m : ℕ} {A : BalancedPresentation r} {A' : BalancedPresentation m}
    (hStab : StabChain A A') :
    ∀ {B : BalancedPresentation r}, ACEquiv A B →
      ∃ B' : BalancedPresentation m, StabChain B B' ∧ ACEquiv A' B' := by
  induction hStab with
  | refl A =>
    intro B hAB
    exact ⟨B, StabChain.refl B, hAB⟩
  | cons _ ih =>
    intro B hAB
    obtain ⟨B', hStabB, hEqv⟩ := ih (acEquiv_stabilize hAB)
    exact ⟨B', StabChain.cons hStabB, hEqv⟩

lemma StabChain.eq_trivialPresentation {r m : ℕ} {P : BalancedPresentation r}
    {T : BalancedPresentation m} (h : StabChain P T) (hP : P = trivialPresentation r) :
    T = trivialPresentation m := by
  induction h with
  | refl _ => exact hP
  | cons _ ih =>
    apply ih
    rw [hP, stabilizePresentation_trivial]

/-- **Church-Rosser Destabilization Elimination for `StableACEquiv`**:
Two balanced presentations `P` and `Q` are `StableACEquiv` (allowing arbitrary interleaved
stabilizations and destabilizations) if and only if they admit pure forward stabilization chains
to a common rank where they are unstabilized `ACEquiv`. -/
theorem stableACEquiv_iff_exists_stabChain_acEquiv {r s : ℕ}
    (P : BalancedPresentation r) (Q : BalancedPresentation s) :
    StableACEquiv P Q ↔
      ∃ (m : ℕ) (P' Q' : BalancedPresentation m),
        StabChain P P' ∧ StabChain Q Q' ∧ ACEquiv P' Q' := by
  constructor
  · intro h
    induction h with
    | ofAC hAC =>
      exact ⟨_, _, _, StabChain.refl _, StabChain.refl _, hAC⟩
    | stab A =>
      exact ⟨_, stabilizePresentation A, stabilizePresentation A,
        StabChain.single A, StabChain.refl _, ACEquiv.refl _⟩
    | symm _ ih =>
      obtain ⟨m, P', Q', hP, hQ, hPQ⟩ := ih
      exact ⟨m, Q', P', hQ, hP, hPQ.symm⟩
    | trans _ _ ihA ihB =>
      obtain ⟨mA, A₁, B₁, hStabA, hStabBA, hACA⟩ := ihA
      obtain ⟨mB, B₂, C₂, hStabBB, hStabC, hACB⟩ := ihB
      obtain ⟨m, B₃, hB₁B₃, hB₂B₃⟩ := hStabBA.diamond hStabBB
      obtain ⟨A₃, hA₁A₃, hB₃A₃⟩ := acEquiv_of_stabChain hB₁B₃ hACA.symm
      obtain ⟨C₃, hC₂C₃, hB₃C₃⟩ := acEquiv_of_stabChain hB₂B₃ hACB
      exact ⟨m, A₃, C₃, hStabA.trans hA₁A₃, hStabC.trans hC₂C₃, hB₃A₃.symm.trans hB₃C₃⟩
  · rintro ⟨m, P', Q', hP, hQ, hPQ⟩
    exact hP.toStableACEquiv.trans ((StableACEquiv.ofAC hPQ).trans hQ.toStableACEquiv.symm)

lemma StabChain.trivial_of_stabChain {r m : ℕ} {P : BalancedPresentation r}
    {P' : BalancedPresentation m} (h : StabChain P P') :
    StabChain (trivialPresentation r) (trivialPresentation m) := by
  induction h with
  | refl _ => exact StabChain.refl _
  | cons _ ih =>
    rw [← stabilizePresentation_trivial] at ih
    exact StabChain.cons ih

/-- **Destabilization Elimination for `StablyACTrivial`**:
A balanced presentation `P` is `StablyACTrivial` if and only if some pure forward stabilization
chain of `P` is unstabilized `ACTrivial`. -/
theorem stablyACTrivial_iff_exists_stabChain_acTrivial {r : ℕ} (P : BalancedPresentation r) :
    StablyACTrivial P ↔
      ∃ (m : ℕ) (P' : BalancedPresentation m), StabChain P P' ∧ ACTrivial P' := by
  unfold StablyACTrivial ACTrivial
  rw [stableACEquiv_iff_exists_stabChain_acEquiv]
  constructor
  · rintro ⟨m, P', T', hP, hT, hPT⟩
    rw [hT.eq_trivialPresentation rfl] at hPT
    exact ⟨m, P', hP, hPT⟩
  · rintro ⟨m, P', hP, hPT⟩
    exact ⟨m, P', trivialPresentation m, hP, hP.trivial_of_stabChain, hPT⟩

/-- Structural invariant linking a graph-relator presentation `Q'` (`Q' zIdx = zIdx⁻¹ * E_m`)
and a stabilized presentation `S'` (`S' zIdx = zIdx`) across arbitrary further stabilizations. -/
def GraphSlotRel (E : FreeGroup (Fin 2)) :
    ∀ {m : ℕ}, BalancedPresentation m → BalancedPresentation m → Prop
  | m, Q', S' =>
    ∃ (zIdx : Fin m) (emb : Fin 2 → Fin m),
      (∀ j : Fin 2, emb j ≠ zIdx) ∧
      Q' zIdx = (FreeGroup.of zIdx)⁻¹ * FreeGroup.map emb E ∧
      S' zIdx = FreeGroup.of zIdx ∧
      (∀ i : Fin m, i ≠ zIdx → Q' i = S' i ∧ killGenHom zIdx (S' i) = S' i)

lemma acEquiv_cancel_twoGen_emb_prefix {m : ℕ} (zIdx : Fin m) (emb : Fin 2 → Fin m)
    (hz : ∀ j : Fin 2, emb j ≠ zIdx) (D : FreeGroup (Fin 2)) :
    ACEquiv
      (updateRelator (trivialPresentation m) zIdx (FreeGroup.map emb D * FreeGroup.of zIdx))
      (trivialPresentation m) := by
  let TA : BalancedPresentation m :=
    updateRelator (trivialPresentation m) zIdx (FreeGroup.map emb D * FreeGroup.of zIdx)
  have hTA_zero : TA (emb 0) = FreeGroup.of (emb 0) := by
    dsimp only [TA]
    rw [updateRelator_other _ _ (hz 0)]
    rfl
  have hStepA : ACEquiv TA (updateRelator TA zIdx (killGenHom (emb 0) (TA zIdx))) :=
    acEquiv_eliminate_trivial_generator TA (hz 0).symm hTA_zero
  let TB : BalancedPresentation m := updateRelator TA zIdx (killGenHom (emb 0) (TA zIdx))
  have hTB_one : TB (emb 1) = FreeGroup.of (emb 1) := by
    dsimp only [TB, TA]
    rw [updateRelator_other _ _ (hz 1), updateRelator_other _ _ (hz 1)]
    rfl
  have hStepB : ACEquiv TB (updateRelator TB zIdx (killGenHom (emb 1) (TB zIdx))) :=
    acEquiv_eliminate_trivial_generator TB (hz 1).symm hTB_one
  have hKillTwo :
      killGenHom (emb 1) (killGenHom (emb 0) (FreeGroup.map emb D)) = 1 := by
    have hcomp :
        (killGenHom (emb 1)).comp ((killGenHom (emb 0)).comp (FreeGroup.map emb)) = 1 := by
      apply FreeGroup.lift.symm.injective
      ext j
      fin_cases j
      · simp [killGenHom, FreeGroup.map.of]
      · by_cases hEq : emb 1 = emb 0
        · simp [killGenHom, FreeGroup.map.of, hEq]
        · simp [killGenHom, FreeGroup.map.of, hEq]
    exact DFunLike.congr_fun hcomp D
  have hEq : updateRelator TB zIdx (killGenHom (emb 1) (TB zIdx)) = trivialPresentation m := by
    dsimp only [TB, TA]
    rw [updateRelator_same, updateRelator_same, updateRelator_twice, updateRelator_twice]
    simp only [map_mul, hKillTwo, one_mul]
    have hzA : killGenHom (emb 0) (FreeGroup.of zIdx) = FreeGroup.of zIdx := by
      simp [killGenHom, (hz 0).symm]
    have hzB : killGenHom (emb 1) (FreeGroup.of zIdx) = FreeGroup.of zIdx := by
      simp [killGenHom, (hz 1).symm]
    rw [hzA, hzB]
    exact updateRelator_noop (trivialPresentation m) zIdx
  rw [hEq] at hStepB
  exact hStepA.trans hStepB

lemma GraphSlotRel.acTrivial_iff {m : ℕ} {E : FreeGroup (Fin 2)}
    {Q' S' : BalancedPresentation m} (hRel : GraphSlotRel E Q' S') :
    ACTrivial Q' ↔ ACTrivial S' := by
  rcases hRel with ⟨zIdx, emb, hz, hQz, hSz, hOther⟩
  let Em : FreeGroup (Fin m) := FreeGroup.map emb E
  let φ : FreeGroup (Fin m) → FreeGroup (Fin m) →* FreeGroup (Fin m) := fun c =>
    FreeGroup.lift (fun k => if k = zIdx then c * FreeGroup.of zIdx else FreeGroup.of k)
  have hφ_fix : ∀ (c w : FreeGroup (Fin m)), killGenHom zIdx w = w → φ c w = w := by
    intro c w hw
    have hcomp : (φ c).comp (killGenHom zIdx) = killGenHom zIdx := by
      apply FreeGroup.lift.symm.injective
      ext k
      by_cases hk : k = zIdx
      · subst hk; simp [killGenHom, φ]
      · simp [killGenHom, φ, hk]
    calc
      φ c w = φ c (killGenHom zIdx w) := by rw [hw]
      _ = ((φ c).comp (killGenHom zIdx)) w := rfl
      _ = killGenHom zIdx w := DFunLike.congr_fun hcomp w
      _ = w := hw
  have hEm_kill : killGenHom zIdx Em = Em := by
    have hcomp : (killGenHom zIdx).comp (FreeGroup.map emb) = FreeGroup.map emb := by
      apply FreeGroup.lift.symm.injective
      ext j
      simp [killGenHom, FreeGroup.map.of, hz j]
    exact DFunLike.congr_fun hcomp E
  have hφ_triv : ∀ D : FreeGroup (Fin 2),
      (fun k => φ (FreeGroup.map emb D) (trivialPresentation m k)) =
        updateRelator (trivialPresentation m) zIdx
          (FreeGroup.map emb D * FreeGroup.of zIdx) := by
    intro D
    funext k
    by_cases hk : k = zIdx
    · subst hk; simp [trivialPresentation, φ, updateRelator]
    · simp [trivialPresentation, φ, updateRelator_other _ _ hk, hk]
  constructor
  · intro hQtriv
    have hMapped := acEquiv_comp_monoidHom (φ Em) hQtriv
    have hLhs :
        (fun k => φ Em (Q' k)) = updateRelator S' zIdx (S' zIdx)⁻¹ := by
      funext k
      by_cases hk : k = zIdx
      · subst k
        rw [updateRelator_same, hQz, hSz, map_mul, map_inv, hφ_fix Em Em hEm_kill]
        have hz_eval : φ Em (FreeGroup.of zIdx) = Em * FreeGroup.of zIdx := by simp [φ]
        rw [hz_eval]
        simp [mul_inv_rev, mul_assoc]
      · rw [updateRelator_other _ _ hk, (hOther k hk).1]
        exact hφ_fix Em (S' k) (hOther k hk).2
    rw [hLhs, hφ_triv E] at hMapped
    have hInv := ACEquiv.single (ACStep.invert S' zIdx)
    exact (hInv.trans hMapped).trans (acEquiv_cancel_twoGen_emb_prefix zIdx emb hz E)
  · intro hStriv
    have hInv : ACEquiv (updateRelator S' zIdx (FreeGroup.of zIdx)⁻¹) S' := by
      have hs := (ACEquiv.single (ACStep.invert S' zIdx)).symm
      rwa [hSz] at hs
    have hMapped := acEquiv_comp_monoidHom (φ (FreeGroup.map emb E⁻¹)) (hInv.trans hStriv)
    have hLhs :
        (fun k => φ (FreeGroup.map emb E⁻¹)
          (updateRelator S' zIdx (FreeGroup.of zIdx)⁻¹ k)) = Q' := by
      funext k
      by_cases hk : k = zIdx
      · subst k
        rw [updateRelator_same, hQz, map_inv]
        have hz_eval :
            φ (FreeGroup.map emb E⁻¹) (FreeGroup.of zIdx) =
              Em⁻¹ * FreeGroup.of zIdx := by
          simp [φ, Em]
        rw [hz_eval]
        simp [Em, mul_inv_rev]
      · rw [updateRelator_other _ _ hk, hφ_fix _ (S' k) (hOther k hk).2]
        exact (hOther k hk).1.symm
    rw [hLhs, hφ_triv E⁻¹] at hMapped
    exact hMapped.trans (acEquiv_cancel_twoGen_emb_prefix zIdx emb hz E⁻¹)

lemma GraphSlotRel.stabilize {m : ℕ} {E : FreeGroup (Fin 2)}
    {Q' S' : BalancedPresentation m} (hRel : GraphSlotRel E Q' S') :
    GraphSlotRel E (stabilizePresentation Q') (stabilizePresentation S') := by
  rcases hRel with ⟨zIdx, emb, hz, hQz, hSz, hOther⟩
  refine ⟨zIdx.castSucc, Fin.castSucc ∘ emb, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Fin.castSucc_inj.not.mpr (hz j)
  · rw [stabilizePresentation_castSucc, hQz, map_mul, map_inv, FreeGroup.map.of,
      FreeGroup.map.comp]
  · rw [stabilizePresentation_castSucc, hSz, FreeGroup.map.of]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · intro _
      refine ⟨by simp, ?_⟩
      simp [killGenHom, (Fin.castSucc_lt_last zIdx).ne.symm]
    · intro i₀ hi
      have hi₀ : i₀ ≠ zIdx := fun h => hi (congrArg Fin.castSucc h)
      refine ⟨by simp [(hOther i₀ hi₀).1], ?_⟩
      rw [stabilizePresentation_castSucc]
      have hcomm :
          (killGenHom zIdx.castSucc).comp (FreeGroup.map Fin.castSucc) =
            (FreeGroup.map Fin.castSucc).comp (killGenHom zIdx) := by
        apply FreeGroup.lift.symm.injective
        ext k
        by_cases hk : k = zIdx
        · subst hk; simp [killGenHom, FreeGroup.map.of]
        · have hne : k.castSucc ≠ zIdx.castSucc := Fin.castSucc_inj.not.mpr hk
          simp [killGenHom, FreeGroup.map.of, hk, hne]
      calc
        killGenHom zIdx.castSucc (FreeGroup.map Fin.castSucc (S' i₀))
            = ((killGenHom zIdx.castSucc).comp (FreeGroup.map Fin.castSucc)) (S' i₀) := rfl
        _ = ((FreeGroup.map Fin.castSucc).comp (killGenHom zIdx)) (S' i₀) :=
            DFunLike.congr_fun hcomm (S' i₀)
        _ = FreeGroup.map Fin.castSucc (killGenHom zIdx (S' i₀)) := rfl
        _ = FreeGroup.map Fin.castSucc (S' i₀) := by rw [(hOther i₀ hi₀).2]

lemma GraphSlotRel.lift_left {m n : ℕ} {E : FreeGroup (Fin 2)}
    {Q' : BalancedPresentation m} {Q'' : BalancedPresentation n}
    (hStab : StabChain Q' Q'') :
    ∀ {S' : BalancedPresentation m}, GraphSlotRel E Q' S' →
      ∃ S'' : BalancedPresentation n, StabChain S' S'' ∧ GraphSlotRel E Q'' S'' := by
  induction hStab with
  | refl _ =>
    intro S' hRel
    exact ⟨S', StabChain.refl S', hRel⟩
  | cons _ ih =>
    intro S' hRel
    obtain ⟨S'', hStabS, hRel''⟩ := ih hRel.stabilize
    exact ⟨S'', StabChain.cons hStabS, hRel''⟩

lemma GraphSlotRel.lift_right {m n : ℕ} {E : FreeGroup (Fin 2)}
    {S' : BalancedPresentation m} {S'' : BalancedPresentation n}
    (hStab : StabChain S' S'') :
    ∀ {Q' : BalancedPresentation m}, GraphSlotRel E Q' S' →
      ∃ Q'' : BalancedPresentation n, StabChain Q' Q'' ∧ GraphSlotRel E Q'' S'' := by
  induction hStab with
  | refl _ =>
    intro Q' hRel
    exact ⟨Q', StabChain.refl Q', hRel⟩
  | cons _ ih =>
    intro Q' hRel
    obtain ⟨Q'', hStabQ, hRel''⟩ := ih hRel.stabilize
    exact ⟨Q'', StabChain.cons hStabQ, hRel''⟩

/-- **Two-to-Three Generator Graph-Stabilization Equivalence**:
Without adding any `AC5` / Tietze substitution axiom, a three-generator presentation
`⟨x, y, z | RA(x, y, z), RB(x, y, z), z⁻¹ * E(x, y)⟩` is `ACTrivial` in `F_3` if and only if the
eliminated two-generator presentation `⟨x, y | RA(x, y, E), RB(x, y, E)⟩` is 1-stably `ACTrivial`
(`ACTrivial (stabilizePresentation Pelim)`), and is `StablyACTrivial` if and only if `Pelim`
is `StablyACTrivial`. -/
theorem acTrivial_threeGen_graph_stabilization_iff
    (RA RB : FreeGroup (Fin 3)) (E : FreeGroup (Fin 2)) :
    let z : FreeGroup (Fin 3) := FreeGroup.of (Fin.last 2)
    let E' : FreeGroup (Fin 3) := FreeGroup.map Fin.castSucc E
    let Q : BalancedPresentation 3 := Fin.lastCases (z⁻¹ * E') ![RA, RB]
    let Pelim : BalancedPresentation 2 := ![substLastHom E RA, substLastHom E RB]
    (ACTrivial Q ↔ ACTrivial (stabilizePresentation Pelim)) ∧
      (StablyACTrivial Q ↔ StablyACTrivial Pelim) := by
  intro z E' Q Pelim
  let Qmid : BalancedPresentation 3 :=
    updateRelator Q (0 : Fin 2).castSucc (substLastEndo E (Q (0 : Fin 2).castSucc))
  let Qclean : BalancedPresentation 3 :=
    Fin.lastCases (z⁻¹ * E') (fun i : Fin 2 => FreeGroup.map Fin.castSucc (Pelim i))
  have hQA : ACEquiv Q Qmid :=
    acEquiv_subst_last_generator Q 0 E (by dsimp only [Q]; exact Fin.lastCases_last)
  have hQmid_last : Qmid (Fin.last 2) = z⁻¹ * E' := by
    dsimp only [Qmid]
    rw [updateRelator_other _ _ (Fin.castSucc_lt_last (0 : Fin 2)).ne.symm]
    dsimp only [Q]
    exact Fin.lastCases_last
  have hQB : ACEquiv Qmid
      (updateRelator Qmid (1 : Fin 2).castSucc (substLastEndo E (Qmid (1 : Fin 2).castSucc))) :=
    acEquiv_subst_last_generator Qmid 1 E hQmid_last
  have hQclean_eq :
      updateRelator Qmid (1 : Fin 2).castSucc (substLastEndo E (Qmid (1 : Fin 2).castSucc)) =
        Qclean := by
    funext m
    refine Fin.lastCases ?_ ?_ m
    · dsimp only [Qmid, Qclean]
      rw [updateRelator_other _ _ (Fin.castSucc_lt_last (1 : Fin 2)).ne.symm,
        updateRelator_other _ _ (Fin.castSucc_lt_last (0 : Fin 2)).ne.symm]
      simp only [Q, Fin.lastCases_last]
    · intro i
      fin_cases i
      · change updateRelator Qmid (1 : Fin 2).castSucc
            (substLastEndo E (Qmid (1 : Fin 2).castSucc)) (0 : Fin 2).castSucc =
          Qclean (0 : Fin 2).castSucc
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [Qmid, Qclean, Pelim]
        rw [updateRelator_same]
        simp only [Q, Fin.lastCases_castSucc, substLastEndo, MonoidHom.comp_apply,
          Matrix.cons_val_zero]
      · change updateRelator Qmid (1 : Fin 2).castSucc
            (substLastEndo E (Qmid (1 : Fin 2).castSucc)) (1 : Fin 2).castSucc =
          Qclean (1 : Fin 2).castSucc
        rw [updateRelator_same]
        dsimp only [Qmid, Qclean, Pelim]
        rw [updateRelator_other _ _ (by decide)]
        simp only [Q, Fin.lastCases_castSucc, substLastEndo, MonoidHom.comp_apply,
          Matrix.cons_val_one]
        rfl
  have hQ_to_clean : ACEquiv Q Qclean := hQA.trans (hQclean_eq ▸ hQB)
  have hBaseRel : GraphSlotRel E Qclean (stabilizePresentation Pelim) := by
    refine ⟨Fin.last 2, Fin.castSucc, fun j => (Fin.castSucc_lt_last j).ne,
      Fin.lastCases_last, Fin.lastCases_last, ?_⟩
    intro i
    refine Fin.lastCases (fun hi => (hi rfl).elim) ?_ i
    intro j _
    refine ⟨by simp [Qclean], ?_⟩
    rw [stabilizePresentation_castSucc]
    have hcomp :
        (killGenHom (Fin.last 2)).comp (FreeGroup.map Fin.castSucc) =
          FreeGroup.map Fin.castSucc := by
      apply FreeGroup.lift.symm.injective
      ext k
      fin_cases k <;> simp [killGenHom, FreeGroup.map.of]
    exact DFunLike.congr_fun hcomp (Pelim j)
  have hAC_iff : ACTrivial Q ↔ ACTrivial (stabilizePresentation Pelim) := by
    have hQ_clean_iff : ACTrivial Q ↔ ACTrivial Qclean :=
      ⟨fun h => hQ_to_clean.symm.trans h, fun h => hQ_to_clean.trans h⟩
    exact hQ_clean_iff.trans hBaseRel.acTrivial_iff
  have hStab_clean_iff : StablyACTrivial Qclean ↔ StablyACTrivial (stabilizePresentation Pelim) := by
    rw [stablyACTrivial_iff_exists_stabChain_acTrivial,
      stablyACTrivial_iff_exists_stabChain_acTrivial]
    constructor
    · rintro ⟨m, Q'', hStabQ, hTrivQ⟩
      obtain ⟨S'', hStabS, hRel''⟩ := hBaseRel.lift_left hStabQ
      exact ⟨m, S'', hStabS, hRel''.acTrivial_iff.mp hTrivQ⟩
    · rintro ⟨m, S'', hStabS, hTrivS⟩
      obtain ⟨Q'', hStabQ, hRel''⟩ := hBaseRel.lift_right hStabS
      exact ⟨m, Q'', hStabQ, hRel''.acTrivial_iff.mpr hTrivS⟩
  have hQ_stab_iff : StablyACTrivial Q ↔ StablyACTrivial Qclean :=
    ⟨fun h => (StableACEquiv.ofAC hQ_to_clean.symm).trans h,
      fun h => (StableACEquiv.ofAC hQ_to_clean).trans h⟩
  have hTrivStab : StableACEquiv (trivialPresentation 2) (trivialPresentation 3) := by
    simpa only [stabilizePresentation_trivial] using StableACEquiv.stab (trivialPresentation 2)
  have hPelim_stab_iff : StablyACTrivial (stabilizePresentation Pelim) ↔ StablyACTrivial Pelim :=
    ⟨fun h => (StableACEquiv.stab Pelim).trans (h.trans hTrivStab.symm),
      fun h => (StableACEquiv.stab Pelim).symm.trans (h.trans hTrivStab)⟩
  exact ⟨hAC_iff, hQ_stab_iff.trans (hStab_clean_iff.trans hPelim_stab_iff)⟩

/-! ### Section E: The Wada-MMS Meridian Theorem and the Shehper-Lisitsa Stabilization Reduction -/

/-- First generator `x` of `FreeGroup (Fin 3)`. -/
def genXThree : FreeGroup (Fin 3) :=
  FreeGroup.of 0

/-- Second generator `y` of `FreeGroup (Fin 3)`. -/
def genYThree : FreeGroup (Fin 3) :=
  FreeGroup.of 1

/-- Third generator `z` of `FreeGroup (Fin 3)`. -/
def genZThree : FreeGroup (Fin 3) :=
  FreeGroup.of 2

/-- First relator `x⁻¹ z [y⁻¹, x⁻¹, z]` of the Myasnikov-Myasnikov-Shpilrain family `P_MMS(w)`. -/
def mmsRelatorA : FreeGroup (Fin 3) :=
  genXThree⁻¹ * genZThree * groupTripleComm genYThree⁻¹ genXThree⁻¹ genZThree

/-- Second relator `y⁻¹ x [y⁻¹, x⁻¹, z⁻¹] [z⁻¹, x]` of the Myasnikov-Myasnikov-Shpilrain family. -/
def mmsRelatorB : FreeGroup (Fin 3) :=
  genYThree⁻¹ * genXThree * groupTripleComm genYThree⁻¹ genXThree⁻¹ genZThree⁻¹ *
    groupComm genZThree⁻¹ genXThree

/-- **Myasnikov-Myasnikov-Shpilrain Three-Generator Presentation `P_MMS(w)`**:
`⟨x, y, z | x⁻¹ z [y⁻¹, x⁻¹, z], y⁻¹ x [y⁻¹, x⁻¹, z⁻¹] [z⁻¹, x], w⟩`. -/
def mmsPresentation (w : FreeGroup (Fin 3)) : BalancedPresentation 3 :=
  ![mmsRelatorA, mmsRelatorB, w]

/-- **Wada-MMS Meridian Triviality Theorem**:
For every meridian generator `m : Fin 3` (`w ∈ {x, y, z}`), `mmsPresentation (FreeGroup.of m)`
is unconditionally `ACTrivial` in `FreeGroup (Fin 3)`. -/
theorem mmsPresentation_acTrivial_of_meridian (m : Fin 3) :
    ACTrivial (mmsPresentation (FreeGroup.of m)) := by
  fin_cases m
  · -- Meridian `w = x` (`m = 0`)
    let P := mmsPresentation (FreeGroup.of (0 : Fin 3))
    let PA := updateRelator P 0 (killGenHom 0 (P 0))
    have hA : ACEquiv P PA :=
      acEquiv_eliminate_trivial_generator P (by decide : (0 : Fin 3) ≠ 2) rfl
    have hPA_zero : PA 0 = genZThree := by
      dsimp only [PA, P, mmsPresentation, mmsRelatorA]
      rw [updateRelator_same]
      simp [groupTripleComm, killGenHom, genXThree, genYThree, genZThree]
    let PB := updateRelator PA 1 (killGenHom 0 (PA 1))
    have hB : ACEquiv PA PB :=
      acEquiv_eliminate_trivial_generator PA (by decide : (1 : Fin 3) ≠ 2)
        (by dsimp only [PA]; rw [updateRelator_other _ _ (by decide)]; rfl)
    have hPB_one : PB 1 = genYThree⁻¹ := by
      dsimp only [PB, PA, P, mmsPresentation, mmsRelatorB]
      rw [updateRelator_same, updateRelator_other _ _ (by decide)]
      simp [groupTripleComm, killGenHom, genXThree, genYThree, genZThree]
    let PC := updateRelator PB 1 (PB 1)⁻¹
    have hC : ACEquiv PB PC := ACEquiv.single (ACStep.invert PB 1)
    have hSwap := acEquiv_swap PC (by decide : (0 : Fin 3) ≠ 2)
    have hEnd :
        updateRelator (updateRelator PC 0 (PC 2)) 2 (PC 0) = trivialPresentation 3 := by
      funext j
      fin_cases j
      · change updateRelator (updateRelator PC 0 (PC 2)) 2 (PC 0) 0 = trivialPresentation 3 0
        rw [updateRelator_other _ _ (by decide), updateRelator_same]
        dsimp only [PC]
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [PB]
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [PA]
        rw [updateRelator_other _ _ (by decide)]
        rfl
      · change updateRelator (updateRelator PC 0 (PC 2)) 2 (PC 0) 1 = trivialPresentation 3 1
        rw [updateRelator_other _ _ (by decide), updateRelator_other _ _ (by decide)]
        dsimp only [PC]
        rw [updateRelator_same, hPB_one, inv_inv]
        rfl
      · change updateRelator (updateRelator PC 0 (PC 2)) 2 (PC 0) 2 = trivialPresentation 3 2
        rw [updateRelator_same]
        dsimp only [PC]
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [PB]
        rw [updateRelator_other _ _ (by decide), hPA_zero]
        rfl
    rw [hEnd] at hSwap
    exact hA.trans (hB.trans (hC.trans hSwap))
  · -- Meridian `w = y` (`m = 1`)
    let P := mmsPresentation (FreeGroup.of (1 : Fin 3))
    let PA := updateRelator P 0 (killGenHom 1 (P 0))
    have hA : ACEquiv P PA :=
      acEquiv_eliminate_trivial_generator P (by decide : (0 : Fin 3) ≠ 2) rfl
    have hPA_zero : PA 0 = genXThree⁻¹ * genZThree := by
      dsimp only [PA, P, mmsPresentation, mmsRelatorA]
      rw [updateRelator_same]
      simp [groupTripleComm, killGenHom, genXThree, genYThree, genZThree]
    let PB := updateRelator PA 1 (killGenHom 1 (PA 1))
    have hB : ACEquiv PA PB :=
      acEquiv_eliminate_trivial_generator PA (by decide : (1 : Fin 3) ≠ 2)
        (by dsimp only [PA]; rw [updateRelator_other _ _ (by decide)]; rfl)
    have hPB_one : PB 1 = genXThree * (genZThree⁻¹ * genXThree * genZThree * genXThree⁻¹) := by
      dsimp only [PB, PA, P, mmsPresentation, mmsRelatorB]
      rw [updateRelator_same, updateRelator_other _ _ (by decide)]
      simp [groupTripleComm, groupComm, killGenHom, genXThree, genYThree, genZThree, mul_assoc]
    let PC := updateRelator PB 1 (genXThree⁻¹ * PB 1 * (genXThree⁻¹)⁻¹)
    have hC : ACEquiv PB PC := acEquiv_conjWord PB 1 genXThree⁻¹
    have hPC_one : PC 1 = genZThree⁻¹ * genXThree * genZThree := by
      dsimp only [PC]
      rw [updateRelator_same, hPB_one]
      simp [mul_assoc]
    let PD := updateRelator PC 1 (PC 0 * PC 1)
    have hD : ACEquiv PC PD := acEquiv_mulLeft PC (by decide : (1 : Fin 3) ≠ 0)
    have hPD_one : PD 1 = genZThree := by
      dsimp only [PD]
      rw [updateRelator_same, hPC_one]
      have hPC_zero : PC 0 = genXThree⁻¹ * genZThree := by
        dsimp only [PC]
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [PB]
        rw [updateRelator_other _ _ (by decide), hPA_zero]
      rw [hPC_zero]
      simp [mul_assoc]
    let PE := updateRelator PD 0 (killGenHom 2 (PD 0))
    have hE : ACEquiv PD PE :=
      acEquiv_eliminate_trivial_generator PD (by decide : (0 : Fin 3) ≠ 1) hPD_one
    have hPE_zero : PE 0 = genXThree⁻¹ := by
      have hPD_zero : PD 0 = genXThree⁻¹ * genZThree := by
        dsimp only [PD]
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [PC]
        rw [updateRelator_other _ _ (by decide)]
        dsimp only [PB]
        rw [updateRelator_other _ _ (by decide), hPA_zero]
      dsimp only [PE]
      rw [updateRelator_same, hPD_zero]
      simp [killGenHom, genXThree, genZThree]
    let PF := updateRelator PE 0 (PE 0)⁻¹
    have hF : ACEquiv PE PF := ACEquiv.single (ACStep.invert PE 0)
    have hSwap := acEquiv_swap PF (by decide : (1 : Fin 3) ≠ 2)
    have hEnd :
        updateRelator (updateRelator PF 1 (PF 2)) 2 (PF 1) = trivialPresentation 3 := by
      funext j
      fin_cases j
      · change updateRelator (updateRelator PF 1 (PF 2)) 2 (PF 1) 0 = trivialPresentation 3 0
        rw [updateRelator_other _ _ (by decide), updateRelator_other _ _ (by decide)]
        dsimp only [PF]
        rw [updateRelator_same, hPE_zero, inv_inv]
        rfl
      · change updateRelator (updateRelator PF 1 (PF 2)) 2 (PF 1) 1 = trivialPresentation 3 1
        rw [updateRelator_other _ _ (by decide), updateRelator_same]
        dsimp only [PF]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PE]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PD]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PC]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PB]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PA]; rw [updateRelator_other _ _ (by decide)]
        rfl
      · change updateRelator (updateRelator PF 1 (PF 2)) 2 (PF 1) 2 = trivialPresentation 3 2
        rw [updateRelator_same]
        dsimp only [PF]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PE]; rw [updateRelator_other _ _ (by decide), hPD_one]
        rfl
    rw [hEnd] at hSwap
    exact hA.trans (hB.trans (hC.trans (hD.trans (hE.trans (hF.trans hSwap)))))
  · -- Meridian `w = z` (`m = 2`)
    let P := mmsPresentation (FreeGroup.of (2 : Fin 3))
    let PA := updateRelator P 0 (killGenHom 2 (P 0))
    have hA : ACEquiv P PA :=
      acEquiv_eliminate_trivial_generator P (by decide : (0 : Fin 3) ≠ 2) rfl
    have hPA_zero : PA 0 = genXThree⁻¹ := by
      dsimp only [PA, P, mmsPresentation, mmsRelatorA]
      rw [updateRelator_same]
      simp [groupTripleComm, killGenHom, genXThree, genYThree, genZThree]
    let PB := updateRelator PA 0 (PA 0)⁻¹
    have hB : ACEquiv PA PB := ACEquiv.single (ACStep.invert PA 0)
    have hPB_zero : PB 0 = genXThree := by
      dsimp only [PB]
      rw [updateRelator_same, hPA_zero, inv_inv]
    let PC := updateRelator PB 1 (killGenHom 2 (PB 1))
    have hC : ACEquiv PB PC :=
      acEquiv_eliminate_trivial_generator PB (by decide : (1 : Fin 3) ≠ 2)
        (by
          dsimp only [PB]; rw [updateRelator_other _ _ (by decide)]
          dsimp only [PA]; rw [updateRelator_other _ _ (by decide)]
          rfl)
    have hPC_one : PC 1 = genYThree⁻¹ * genXThree := by
      dsimp only [PC]
      rw [updateRelator_same]
      dsimp only [PB]; rw [updateRelator_other _ _ (by decide)]
      dsimp only [PA]; rw [updateRelator_other _ _ (by decide)]
      dsimp only [P, mmsPresentation, mmsRelatorB]
      simp [groupTripleComm, killGenHom, genXThree, genYThree, genZThree]
    let PD := updateRelator PC 1 (killGenHom 0 (PC 1))
    have hD : ACEquiv PC PD :=
      acEquiv_eliminate_trivial_generator PC (by decide : (1 : Fin 3) ≠ 0)
        (by dsimp only [PC]; rw [updateRelator_other _ _ (by decide)]; exact hPB_zero)
    have hPD_one : PD 1 = genYThree⁻¹ := by
      dsimp only [PD]
      rw [updateRelator_same, hPC_one]
      simp [killGenHom, genXThree, genYThree]
    let PE := updateRelator PD 1 (PD 1)⁻¹
    have hE : ACEquiv PD PE := ACEquiv.single (ACStep.invert PD 1)
    have hEnd : PE = trivialPresentation 3 := by
      funext j
      fin_cases j
      · change PE 0 = trivialPresentation 3 0
        dsimp only [PE]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PD]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PC]; rw [updateRelator_other _ _ (by decide)]
        exact hPB_zero
      · change PE 1 = trivialPresentation 3 1
        dsimp only [PE]
        rw [updateRelator_same, hPD_one, inv_inv]
        rfl
      · change PE 2 = trivialPresentation 3 2
        dsimp only [PE]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PD]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PC]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PB]; rw [updateRelator_other _ _ (by decide)]
        dsimp only [PA]; rw [updateRelator_other _ _ (by decide)]
        rfl
    rw [hEnd] at hE
    exact hA.trans (hB.trans (hC.trans (hD.trans hE)))

/-- Non-meridian word `w_SL = x⁻¹ y z` studied by Shehper et al. (`arXiv:2408.15332`) and
Lisitsa (`arXiv:2501.18601`, *J. Comput. Algebra* 2025). -/
def shehperLisitsaWord : FreeGroup (Fin 3) :=
  genXThree⁻¹ * genYThree * genZThree

/-- **Shehper-Lisitsa Two-Generator Presentation `P_SL`** (`arXiv:2408.15332`, `arXiv:2501.18601`),
obtained from `P_MMS(x⁻¹ y z)` by substituting `z = y⁻¹ x`. -/
def shehperLisitsaPresentation : BalancedPresentation 2 :=
  ![substLastHom (genY⁻¹ * genX) mmsRelatorA, substLastHom (genY⁻¹ * genX) mmsRelatorB]

/-- Explicit length-25 (`13 + 12`) reduced free-group word form of `shehperLisitsaPresentation`. -/
theorem shehperLisitsaPresentation_explicit :
    shehperLisitsaPresentation 0 =
      genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY * genX * (genY ^ 2)⁻¹ *
        genX * genY * genX⁻¹ * genY ∧
    shehperLisitsaPresentation 1 =
      genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY ^ 2 * genX⁻¹ * genY⁻¹ *
        genX * genY * genX * genY⁻¹ := by
  have hX : substLastHom (genY⁻¹ * genX) genXThree = genX := by
    change substLastHom (genY⁻¹ * genX) (FreeGroup.of (0 : Fin 2).castSucc) = genX
    simp [substLastHom]
    exact Fin.lastCases_castSucc 0
  have hY : substLastHom (genY⁻¹ * genX) genYThree = genY := by
    change substLastHom (genY⁻¹ * genX) (FreeGroup.of (1 : Fin 2).castSucc) = genY
    simp [substLastHom]
    exact Fin.lastCases_castSucc 1
  have hZ : substLastHom (genY⁻¹ * genX) genZThree = genY⁻¹ * genX := by
    change substLastHom (genY⁻¹ * genX) (FreeGroup.of (Fin.last 2)) = genY⁻¹ * genX
    simp [substLastHom]
    exact Fin.lastCases_last
  constructor
  · simp only [shehperLisitsaPresentation, mmsRelatorA, groupTripleComm, groupComm,
      Matrix.cons_val_zero, map_mul, map_inv, hX, hY, hZ]
    simp [pow_two, mul_assoc, mul_inv_rev]
  · simp only [shehperLisitsaPresentation, mmsRelatorB, groupTripleComm, groupComm,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_inv, hX, hY, hZ]
    simp [pow_two, mul_assoc, mul_inv_rev]

/-- **Shehper-Lisitsa / MMS Stabilization Equivalence**:
Unlike the Wada meridian cases `w ∈ {x, y, z}` (which are unconditionally `ACTrivial`),
`mmsPresentation (x⁻¹ y z)` is `ACTrivial` in `F_3` if and only if the length-25 two-generator
presentation `shehperLisitsaPresentation` is 1-stably `ACTrivial`, and is `StablyACTrivial`
if and only if `shehperLisitsaPresentation` is `StablyACTrivial`. -/
theorem mms_shehperLisitsa_stabilization_iff :
    (ACTrivial (mmsPresentation shehperLisitsaWord) ↔
      ACTrivial (stabilizePresentation shehperLisitsaPresentation)) ∧
    (StablyACTrivial (mmsPresentation shehperLisitsaWord) ↔
      StablyACTrivial shehperLisitsaPresentation) := by
  let Qgraph : BalancedPresentation 3 :=
    Fin.lastCases
      ((FreeGroup.of (Fin.last 2))⁻¹ * FreeGroup.map Fin.castSucc (genY⁻¹ * genX))
      ![mmsRelatorA, mmsRelatorB]
  have hInv : ACEquiv (mmsPresentation shehperLisitsaWord) Qgraph := by
    have hs := ACEquiv.single (ACStep.invert (mmsPresentation shehperLisitsaWord) 2)
    have hEq :
        updateRelator (mmsPresentation shehperLisitsaWord) 2
            (mmsPresentation shehperLisitsaWord 2)⁻¹ = Qgraph := by
      funext j
      fin_cases j
      · change updateRelator (mmsPresentation shehperLisitsaWord) 2
            (mmsPresentation shehperLisitsaWord 2)⁻¹ 0 = Qgraph (0 : Fin 2).castSucc
        rw [updateRelator_other _ _ (by decide)]
        simp only [Qgraph, Fin.lastCases_castSucc, mmsPresentation, Matrix.cons_val_zero]
      · change updateRelator (mmsPresentation shehperLisitsaWord) 2
            (mmsPresentation shehperLisitsaWord 2)⁻¹ 1 = Qgraph (1 : Fin 2).castSucc
        rw [updateRelator_other _ _ (by decide)]
        simp only [Qgraph, Fin.lastCases_castSucc, mmsPresentation, Matrix.cons_val_one,
          Matrix.cons_val_zero]
      · change updateRelator (mmsPresentation shehperLisitsaWord) 2
            (mmsPresentation shehperLisitsaWord 2)⁻¹ 2 = Qgraph (Fin.last 2)
        rw [updateRelator_same]
        have hTwo : mmsPresentation shehperLisitsaWord 2 = shehperLisitsaWord := rfl
        rw [hTwo]
        simp only [Qgraph, Fin.lastCases_last, shehperLisitsaWord, genXThree, genYThree, genZThree,
          genX, genY, map_mul, map_inv, FreeGroup.map.of, mul_inv_rev, mul_assoc]
        rfl
    rwa [hEq] at hs
  obtain ⟨hAC, hStab⟩ :=
    acTrivial_threeGen_graph_stabilization_iff mmsRelatorA mmsRelatorB (genY⁻¹ * genX)
  have hAC_inv : ACTrivial (mmsPresentation shehperLisitsaWord) ↔ ACTrivial Qgraph :=
    ⟨fun h => hInv.symm.trans h, fun h => hInv.trans h⟩
  have hStab_inv : StablyACTrivial (mmsPresentation shehperLisitsaWord) ↔ StablyACTrivial Qgraph :=
    ⟨fun h => (StableACEquiv.ofAC hInv.symm).trans h, fun h => (StableACEquiv.ofAC hInv).trans h⟩
  exact ⟨hAC_inv.trans hAC, hStab_inv.trans hStab⟩

end TruthMines.AndrewsCurtisConjecture
