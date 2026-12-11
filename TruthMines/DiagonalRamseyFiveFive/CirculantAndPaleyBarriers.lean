import TruthMines.DiagonalRamseyFiveFive.ExooFortyTwoLowerBoundAndExtensionBarrier

/-!
# Sharp Circulant Ceiling ($N = 41$), Paley $P(41)$ Collapse, and Complete $N \in \{42, 43\}$ Circulant Exhaustion

While small diagonal Ramsey lower bounds are achieved by quadratic-residue Paley circulants —
$R(3, 3) > 5$ via $P(5) = C_5(\{1\})$ and $R(4, 4) > 17$ via $P(17) = C_{17}(\{1, 2, 4, 8\})$ —
both heuristics break down before $R(5, 5)$:

1. **Failure of the Paley Graph $P(41)$ and Sharp $(5, 5)$-Free Circulant at $N = 41$**:
   - `paleyFortyOne_has_five_clique_and_not_ramseyFree`: the $41$-vertex Paley graph
     $P(41) = C_{41}(\{1, 2, 4, 5, 8, 9, 10, 16, 18, 20\})$ fails to be $(5, 5)$-Ramsey-free,
     containing both $5$-cliques and $5$-independent sets.
   - `isRamseyFree_circulantFortyOne`: the non-residue circulant
     $C_{41}(\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\})$ is $(5, 5)$-Ramsey-free ($42 \le R(5, 5)$).
   - `exooBaseCirculantFortyThree_has_clique_and_no_indep`: Exoo's unmodified cyclic seed
     $C_{43}(S_{43})$ already avoids all $5$-independent sets yet contains $5$-cliques, forcing
     vertex deletion and symmetry-breaking edge flips.
2. **Complete Pure-Kernel Circulant Exhaustion at $N = 42$ and $N = 43$**:
   - `no_ramseyFree_circulantByPred_fortyTwo` & `no_ramseyFree_circulantGraph_fortyTwo`: no
     circulant graph on $42$ vertices is $(5, 5)$-Ramsey-free (certifying that no circulant graph
     can match Exoo's $42$-vertex lower bound).
   - `no_ramseyFree_circulantByPred_fortyThree` & `no_ramseyFree_circulantGraph_fortyThree`: no
     circulant graph on $43$ vertices is $(5, 5)$-Ramsey-free (certifying that improving
     $R(5, 5) \ge 43$ to $44$ is impossible within the circulant class).
   - Note that $\mathbb{Z}_{42}$ and $\mathbb{Z}_{43}$ are non-nested cyclic groups (a circulant on
     $43$ vertices does not restrict to a circulant on $42$ vertices), so the two orders require
     independent height-$21$ refutation trees ($2{,}627$ and $3{,}140$ nodes, respectively).
-/

set_option autoImplicit false

namespace TruthMines.DiagonalRamseyFiveFive

/-! ## Section A: Predicate-Parameterized Circulants and Color-Complement Symmetry -/

/-- Circulant simple graph on `Fin n` determined by an arbitrary chord predicate `p : ℕ → Bool`. -/
def circulantByPred (n : ℕ) (p : ℕ → Bool) : SymGraph n where
  adj u v := !(u == v) && p (chordDist u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have huv : (u == v) = false := beq_eq_false_iff_ne.mpr h
      have hvu : (v == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      rw [huv, hvu, chordDist_comm]
  loopless u := by simp

theorem circulantGraph_eq_circulantByPred (n : ℕ) (chords : List ℕ) :
    circulantGraph n chords = circulantByPred n (fun d => chords.contains d) :=
  rfl

/-- The complement of a circulant graph with chord predicate `p` is the circulant graph with
negated chord predicate `fun d => !p d`. -/
theorem circulantByPred_compl (n : ℕ) (p : ℕ → Bool) :
    (circulantByPred n p).compl = circulantByPred n (fun d => !p d) := by
  dsimp [SymGraph.compl, circulantByPred]
  congr 1
  funext u v
  by_cases h : u = v
  · subst h; simp
  · have huv : (u == v) = false := beq_eq_false_iff_ne.mpr h
    simp [h, huv]

/-- Diagonal Ramsey-freeness `IsRamseyFree G s s` is invariant under graph complementation. -/
theorem isRamseyFree_compl_symm {n s : ℕ} {G : SymGraph n} (h : IsRamseyFree G s s) :
    IsRamseyFree G.compl s s := by
  refine ⟨h.2, ?_⟩
  unfold HasIndep
  rw [hasClique_compl_compl]
  exact h.1

/-! ## Section B: Sharpness at $N = 41$, Paley $P(41)$ Failure, and Exoo's $\mathbb{Z}_{43}$ Seed -/

/-- Chord list $\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\}$ witnessing a $(5, 5)$-Ramsey-free circulant
on $41$ vertices. -/
def circulantFortyOneChords : List ℕ :=
  [1, 2, 3, 5, 8, 12, 13, 16, 17, 19]

/-- **Sharp $(5, 5)$-Free Circulant at $N = 41$**:
$C_{41}(\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\})$ contains neither a $5$-clique nor a
$5$-independent set. -/
theorem isRamseyFree_circulantFortyOne :
    IsRamseyFree (circulantGraph 41 circulantFortyOneChords) 5 5 :=
  isRamseyFreeBool_sound (by decide +kernel)

/-- Quadratic residues modulo $41$ folded to chord lengths $\{1, \dots, 20\}$:
$\{1, 2, 4, 5, 8, 9, 10, 16, 18, 20\}$. -/
def paleyFortyOneChords : List ℕ :=
  [1, 2, 4, 5, 8, 9, 10, 16, 18, 20]

/-- The $41$-vertex Paley graph $P(41)$ on $\mathbb{Z}_{41}$. -/
def paleyFortyOneGraph : SymGraph 41 :=
  circulantGraph 41 paleyFortyOneChords

/-- **Collapse of the Quadratic-Residue Paley Construction at $N = 41$**:
Unlike $P(5)$ for $R(3, 3)$ and $P(17)$ for $R(4, 4)$, the Paley graph $P(41)$ contains both
$5$-cliques and $5$-independent sets and is therefore not $(5, 5)$-Ramsey-free. -/
theorem paleyFortyOne_has_five_clique_and_not_ramseyFree :
    HasClique paleyFortyOneGraph 5 ∧
      HasIndep paleyFortyOneGraph 5 ∧
      ¬ IsRamseyFree paleyFortyOneGraph 5 5 := by
  have hCl : HasClique paleyFortyOneGraph 5 :=
    (hasCliqueBool_eq_true_iff paleyFortyOneGraph 5).mp (by decide +kernel)
  have hIn : HasIndep paleyFortyOneGraph 5 :=
    (hasCliqueBool_eq_true_iff paleyFortyOneGraph.compl 5).mp (by decide +kernel)
  exact ⟨hCl, hIn, fun hFree => hFree.1 hCl⟩

/-- **Asymmetric Obstruction of Exoo's $\mathbb{Z}_{43}$ Seed $C_{43}(S_{43})$**:
The unmodified $43$-vertex circulant `circulantGraph 43 exooBaseChords` already avoids all
$5$-independent sets, yet contains $5$-cliques (necessitating Exoo's vertex deletion and $16$
symmetry-breaking edge flips). -/
theorem exooBaseCirculantFortyThree_has_clique_and_no_indep :
    HasClique (circulantGraph 43 exooBaseChords) 5 ∧
      ¬ HasIndep (circulantGraph 43 exooBaseChords) 5 ∧
      ¬ IsRamseyFree (circulantGraph 43 exooBaseChords) 5 5 := by
  have hCl : HasClique (circulantGraph 43 exooBaseChords) 5 :=
    (hasCliqueBool_eq_true_iff (circulantGraph 43 exooBaseChords) 5).mp (by decide +kernel)
  have hNoIn : ¬ HasIndep (circulantGraph 43 exooBaseChords) 5 := by
    intro hIn
    have hT : hasCliqueBool (circulantGraph 43 exooBaseChords).compl 5 = true :=
      (hasCliqueBool_eq_true_iff (circulantGraph 43 exooBaseChords).compl 5).mpr hIn
    have hF : hasCliqueBool (circulantGraph 43 exooBaseChords).compl 5 = false := by
      decide +kernel
    rw [hF] at hT
    contradiction
  exact ⟨hCl, hNoIn, fun hFree => hFree.1 hCl⟩

/-! ## Section C: Pure-Kernel Height-Bounded Tree Verifier for Circulant Exhaustion -/

/-- Consistency of a partial chord assignment `env` with a chord predicate `p : ℕ → Bool`. -/
def ChordEnvAgrees (p : ℕ → Bool) (env : List (ℕ × Bool)) : Prop :=
  ∀ k val, envLookup env k = some val → p k = val

theorem chordEnvAgrees_cons {p : ℕ → Bool} {env : List (ℕ × Bool)} {k : ℕ} {val : Bool}
    (hEnv : ChordEnvAgrees p env) (hpk : p k = val) :
    ChordEnvAgrees p ((k, val) :: env) := by
  intro m v hLook
  unfold envLookup at hLook
  by_cases hEq : k == m
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at hLook
    have hkm : k = m := eq_of_beq hEq
    subst hkm
    exact hpk.trans hLook
  · simp only [hEq] at hLook
    exact hEnv m v hLook

theorem chordEnvAgrees_singleton {p : ℕ → Bool} {k : ℕ} {val : Bool} (hpk : p k = val) :
    ChordEnvAgrees p [(k, val)] :=
  chordEnvAgrees_cons (fun _ _ h => by simp [envLookup] at h) hpk

/-- Fast proof-free `ℕ` chord distance matching `chordDist` on `Fin n` without `LinearOrder`
instances during kernel reduction. -/
def natChordDist (n a b : ℕ) : ℕ :=
  let diff := if Nat.ble a b then b - a else a - b
  let comp := n - diff
  if Nat.ble diff comp then diff else comp

theorem natChordDist_eq_chordDist {n : ℕ} (u v : Fin n) :
    natChordDist n u.1 v.1 = chordDist u v := by
  unfold natChordDist chordDist
  by_cases hLe : u.1 ≤ v.1
  · have hBle : Nat.ble u.1 v.1 = true := Nat.ble_eq.mpr hLe
    simp only [hLe, hBle, ↓reduceIte]
    by_cases hMin : v.1 - u.1 ≤ n - (v.1 - u.1)
    · have hMinB : Nat.ble (v.1 - u.1) (n - (v.1 - u.1)) = true := Nat.ble_eq.mpr hMin
      simp [hMinB, Nat.min_eq_left hMin]
    · have hMinB : Nat.ble (v.1 - u.1) (n - (v.1 - u.1)) = false := by
        cases hB : Nat.ble (v.1 - u.1) (n - (v.1 - u.1))
        · rfl
        · exfalso; exact hMin (Nat.ble_eq.mp hB)
      have hMin' : n - (v.1 - u.1) ≤ v.1 - u.1 := by omega
      simp [hMinB, Nat.min_eq_right hMin']
  · have hBle : Nat.ble u.1 v.1 = false := by
      cases hB : Nat.ble u.1 v.1
      · rfl
      · exfalso; exact hLe (Nat.ble_eq.mp hB)
    simp only [hLe, hBle]
    by_cases hMin : u.1 - v.1 ≤ n - (u.1 - v.1)
    · have hMinB : Nat.ble (u.1 - v.1) (n - (u.1 - v.1)) = true := Nat.ble_eq.mpr hMin
      simp [hMinB, Nat.min_eq_left hMin]
    · have hMinB : Nat.ble (u.1 - v.1) (n - (u.1 - v.1)) = false := by
        cases hB : Nat.ble (u.1 - v.1) (n - (u.1 - v.1))
        · rfl
        · exfalso; exact hMin (Nat.ble_eq.mp hB)
      have hMin' : n - (u.1 - v.1) ≤ u.1 - v.1 := by omega
      simp [hMinB, Nat.min_eq_right hMin']

/-- Checks that `env` assigns `color` to `natChordDist n a b`. -/
def natPairOkContra (n : ℕ) (env : List (ℕ × Bool)) (color : Bool) (a b : ℕ) : Bool :=
  envLookup env (natChordDist n a b) == some color

/-- Checks that either `natChordDist n a b = ch` or `env` assigns `color` to `natChordDist n a b`. -/
def natPairOkUnit (n : ℕ) (env : List (ℕ × Bool)) (color : Bool) (ch a b : ℕ) : Bool :=
  (natChordDist n a b == ch) || (envLookup env (natChordDist n a b) == some color)

/-- Validates a contradiction leaf `(0, xB, xC, xD, xE)` against `env`. -/
def isValidCircContra (n : ℕ) (env : List (ℕ × Bool)) (color : Bool)
    (xB xC xD xE : ℕ) : Bool :=
  Nat.blt 0 xB && Nat.blt xB xC && Nat.blt xC xD && Nat.blt xD xE && Nat.blt xE n &&
  natPairOkContra n env color 0 xB &&
  natPairOkContra n env color 0 xC &&
  natPairOkContra n env color 0 xD &&
  natPairOkContra n env color 0 xE &&
  natPairOkContra n env color xB xC &&
  natPairOkContra n env color xB xD &&
  natPairOkContra n env color xB xE &&
  natPairOkContra n env color xC xD &&
  natPairOkContra n env color xC xE &&
  natPairOkContra n env color xD xE

/-- Validates a unit-propagation step forcing `p ch = !color` via `(0, xB, xC, xD, xE)`. -/
def isValidCircUnit (n : ℕ) (env : List (ℕ × Bool)) (color : Bool) (ch : ℕ)
    (xB xC xD xE : ℕ) : Bool :=
  Nat.blt 0 xB && Nat.blt xB xC && Nat.blt xC xD && Nat.blt xD xE && Nat.blt xE n &&
  natPairOkUnit n env color ch 0 xB &&
  natPairOkUnit n env color ch 0 xC &&
  natPairOkUnit n env color ch 0 xD &&
  natPairOkUnit n env color ch 0 xE &&
  natPairOkUnit n env color ch xB xC &&
  natPairOkUnit n env color ch xB xD &&
  natPairOkUnit n env color ch xB xE &&
  natPairOkUnit n env color ch xC xD &&
  natPairOkUnit n env color ch xC xE &&
  natPairOkUnit n env color ch xD xE

/-- If all $10$ chord distances among five strictly ordered vertices `vA < vB < vC < vD < vE` take
color `color` under `p`, then `circulantByPred n p` is not $(5, 5)$-Ramsey-free. -/
theorem not_isRamseyFree_circulantByPred_of_ten_pairs {n : ℕ} (p : ℕ → Bool) (color : Bool)
    (vA vB vC vD vE : Fin n)
    (hAB : vA.1 < vB.1) (hBC : vB.1 < vC.1) (hCD : vC.1 < vD.1) (hDE : vD.1 < vE.1)
    (pAB : p (chordDist vA vB) = color)
    (pAC : p (chordDist vA vC) = color)
    (pAD : p (chordDist vA vD) = color)
    (pAE : p (chordDist vA vE) = color)
    (pBC : p (chordDist vB vC) = color)
    (pBD : p (chordDist vB vD) = color)
    (pBE : p (chordDist vB vE) = color)
    (pCD : p (chordDist vC vD) = color)
    (pCE : p (chordDist vC vE) = color)
    (pDE : p (chordDist vD vE) = color) :
    ¬ IsRamseyFree (circulantByPred n p) 5 5 := by
  let S : Finset (Fin n) := {vA, vB, vC, vD, vE}
  have nAB : vA ≠ vB := fun h => by have := congrArg Fin.val h; omega
  have nAC : vA ≠ vC := fun h => by have := congrArg Fin.val h; omega
  have nAD : vA ≠ vD := fun h => by have := congrArg Fin.val h; omega
  have nAE : vA ≠ vE := fun h => by have := congrArg Fin.val h; omega
  have nBC : vB ≠ vC := fun h => by have := congrArg Fin.val h; omega
  have nBD : vB ≠ vD := fun h => by have := congrArg Fin.val h; omega
  have nBE : vB ≠ vE := fun h => by have := congrArg Fin.val h; omega
  have nCD : vC ≠ vD := fun h => by have := congrArg Fin.val h; omega
  have nCE : vC ≠ vE := fun h => by have := congrArg Fin.val h; omega
  have nDE : vD ≠ vE := fun h => by have := congrArg Fin.val h; omega
  have hANot : vA ∉ ({vB, vC, vD, vE} : Finset (Fin n)) := by simp [nAB, nAC, nAD, nAE]
  have hBNot : vB ∉ ({vC, vD, vE} : Finset (Fin n)) := by simp [nBC, nBD, nBE]
  have hCNot : vC ∉ ({vD, vE} : Finset (Fin n)) := by simp [nCD, nCE]
  have hDNot : vD ∉ ({vE} : Finset (Fin n)) := by simp [nDE]
  have hCard : S.card = 5 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hANot,
        Finset.card_insert_of_notMem hBNot,
        Finset.card_insert_of_notMem hCNot,
        Finset.card_insert_of_notMem hDNot,
        Finset.card_singleton]
  have hEdge : ∀ x y : Fin n, x ≠ y → p (chordDist x y) = color →
      (circulantByPred n p).adj x y = color := by
    intro x y hNe hp
    dsimp [circulantByPred]
    have hxy : (x == y) = false := beq_eq_false_iff_ne.mpr hNe
    simp [hxy, hp]
  have hAll : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (circulantByPred n p).adj x y = color := by
    intro x hx y hy hNe
    dsimp [S] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hNe
    · exact hEdge _ _ hNe pAB
    · exact hEdge _ _ hNe pAC
    · exact hEdge _ _ hNe pAD
    · exact hEdge _ _ hNe pAE
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pAB)
    · exact absurd rfl hNe
    · exact hEdge _ _ hNe pBC
    · exact hEdge _ _ hNe pBD
    · exact hEdge _ _ hNe pBE
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pAC)
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pBC)
    · exact absurd rfl hNe
    · exact hEdge _ _ hNe pCD
    · exact hEdge _ _ hNe pCE
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pAD)
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pBD)
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pCD)
    · exact absurd rfl hNe
    · exact hEdge _ _ hNe pDE
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pAE)
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pBE)
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pCE)
    · exact hEdge _ _ hNe (by rw [chordDist_comm]; exact pDE)
    · exact absurd rfl hNe
  intro hFree
  cases color
  · apply hFree.2
    rw [hasIndep_iff]
    exact ⟨S, hCard, hAll⟩
  · apply hFree.1
    exact ⟨S, hCard, hAll⟩

theorem isValidCircContra_refutes {n : ℕ} {p : ℕ → Bool} {env : List (ℕ × Bool)}
    {color : Bool} {xB xC xD xE : ℕ}
    (hValid : isValidCircContra n env color xB xC xD xE = true)
    (hEnv : ChordEnvAgrees p env)
    (hFree : IsRamseyFree (circulantByPred n p) 5 5) : False := by
  unfold isValidCircContra natPairOkContra at hValid
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, and_assoc] at hValid
  rcases hValid with ⟨hAB, hBC, hCD, hDE, hEN, lAB, lAC, lAD, lAE, lBC, lBD, lBE, lCD, lCE, lDE⟩
  let vA : Fin n := ⟨0, by omega⟩
  let vB : Fin n := ⟨xB, by omega⟩
  let vC : Fin n := ⟨xC, by omega⟩
  let vD : Fin n := ⟨xD, by omega⟩
  let vE : Fin n := ⟨xE, by omega⟩
  have liftLook : ∀ (u v : Fin n),
      envLookup env (natChordDist n u.1 v.1) = some color → p (chordDist u v) = color := by
    intro u v hL
    rw [natChordDist_eq_chordDist u v] at hL
    exact hEnv _ _ hL
  exact not_isRamseyFree_circulantByPred_of_ten_pairs p color vA vB vC vD vE
    hAB hBC hCD hDE
    (liftLook vA vB lAB) (liftLook vA vC lAC) (liftLook vA vD lAD) (liftLook vA vE lAE)
    (liftLook vB vC lBC) (liftLook vB vD lBD) (liftLook vB vE lBE)
    (liftLook vC vD lCD) (liftLook vC vE lCE) (liftLook vD vE lDE)
    hFree

theorem isValidCircUnit_forces {n : ℕ} {p : ℕ → Bool} {env : List (ℕ × Bool)}
    {color : Bool} {ch xB xC xD xE : ℕ}
    (hValid : isValidCircUnit n env color ch xB xC xD xE = true)
    (hEnv : ChordEnvAgrees p env)
    (hFree : IsRamseyFree (circulantByPred n p) 5 5) :
    p ch = !color := by
  have hNotEq : p ch ≠ color := by
    intro hpCh
    unfold isValidCircUnit at hValid
    simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hValid
    rcases hValid with ⟨hAB, hBC, hCD, hDE, hEN, uAB, uAC, uAD, uAE, uBC, uBD, uBE, uCD, uCE, uDE⟩
    let vA : Fin n := ⟨0, by omega⟩
    let vB : Fin n := ⟨xB, by omega⟩
    let vC : Fin n := ⟨xC, by omega⟩
    let vD : Fin n := ⟨xD, by omega⟩
    let vE : Fin n := ⟨xE, by omega⟩
    have evalPair : ∀ (u v : Fin n), natPairOkUnit n env color ch u.1 v.1 = true →
        p (chordDist u v) = color := by
      intro u v hOk
      unfold natPairOkUnit at hOk
      rw [natChordDist_eq_chordDist u v] at hOk
      simp only [Bool.or_eq_true, beq_iff_eq] at hOk
      rcases hOk with hEqCh | hLook
      · rw [hEqCh]; exact hpCh
      · exact hEnv _ _ hLook
    exact not_isRamseyFree_circulantByPred_of_ten_pairs p color vA vB vC vD vE
      hAB hBC hCD hDE
      (evalPair vA vB uAB) (evalPair vA vC uAC) (evalPair vA vD uAD) (evalPair vA vE uAE)
      (evalPair vB vC uBC) (evalPair vB vD uBD) (evalPair vB vE uBE)
      (evalPair vC vD uCD) (evalPair vC vE uCE) (evalPair vD vE uDE)
      hFree
  cases hVal : p ch <;> cases color <;> simp_all

/-- Height-$21$ refutation tree for circulant chord assignments, with base-$64$-packed $5$-clique
witness `(0, packed % 64, (packed / 64) % 64, (packed / 4096) % 64, packed / 262144)`. -/
inductive ChordCertTree where
  | contra (color : Bool) (packed : ℕ)
  | unit (color : Bool) (ch packed : ℕ) (next : ChordCertTree)
  | branch (ch : ℕ) (ifFalse ifTrue : ChordCertTree)

/-- Pure-kernel Boolean verifier for `ChordCertTree`. -/
def checkChordCertTree (n : ℕ) (env : List (ℕ × Bool)) : ChordCertTree → Bool
  | .contra color packed =>
      isValidCircContra n env color
        (packed % 64) ((packed / 64) % 64) ((packed / 4096) % 64) (packed / 262144)
  | .unit color ch packed next =>
      isValidCircUnit n env color ch
        (packed % 64) ((packed / 64) % 64) ((packed / 4096) % 64) (packed / 262144) &&
      checkChordCertTree n ((ch, !color) :: env) next
  | .branch ch ifFalse ifTrue =>
      checkChordCertTree n ((ch, false) :: env) ifFalse &&
      checkChordCertTree n ((ch, true) :: env) ifTrue

/-- Soundness of `checkChordCertTree`: any verified tree refutes `IsRamseyFree (circulantByPred n p) 5 5`
under `ChordEnvAgrees p env`. -/
theorem checkChordCertTree_refutes (n : ℕ) (p : ℕ → Bool)
    (hFree : IsRamseyFree (circulantByPred n p) 5 5) :
    ∀ (tree : ChordCertTree) (env : List (ℕ × Bool)),
      checkChordCertTree n env tree = true → ChordEnvAgrees p env → False
  | .contra color packed, env, hCheck, hEnv =>
      isValidCircContra_refutes hCheck hEnv hFree
  | .unit color ch packed next, env, hCheck, hEnv => by
      unfold checkChordCertTree at hCheck
      simp only [Bool.and_eq_true] at hCheck
      have hForced : p ch = !color := isValidCircUnit_forces hCheck.1 hEnv hFree
      exact checkChordCertTree_refutes n p hFree next ((ch, !color) :: env) hCheck.2
        (chordEnvAgrees_cons hEnv hForced)
  | .branch ch ifFalse ifTrue, env, hCheck, hEnv => by
      unfold checkChordCertTree at hCheck
      simp only [Bool.and_eq_true] at hCheck
      cases hp : p ch
      · exact checkChordCertTree_refutes n p hFree ifFalse ((ch, false) :: env) hCheck.1
          (chordEnvAgrees_cons hEnv hp)
      · exact checkChordCertTree_refutes n p hFree ifTrue ((ch, true) :: env) hCheck.2
          (chordEnvAgrees_cons hEnv hp)

/-- Master reduction incorporating `chord 1` complement symmetry: if `checkChordCertTree` accepts a
tree from `[(1, true)]`, then NO chord predicate `p : ℕ → Bool` makes `circulantByPred n p`
$(5, 5)$-Ramsey-free. -/
theorem no_ramseyFree_circulantByPred_of_tree (n : ℕ) (cert : ChordCertTree)
    (hCert : checkChordCertTree n [(1, true)] cert = true) :
    ∀ p : ℕ → Bool, ¬ IsRamseyFree (circulantByPred n p) 5 5 := by
  intro p hFree
  cases hp : p 1
  · have hFreeCompl : IsRamseyFree (circulantByPred n (fun d => !p d)) 5 5 := by
      rw [← circulantByPred_compl]
      exact isRamseyFree_compl_symm hFree
    have hpCompl : (!p 1) = true := by simp [hp]
    exact checkChordCertTree_refutes n (fun d => !p d) hFreeCompl cert [(1, true)]
      hCert (chordEnvAgrees_singleton hpCompl)
  · exact checkChordCertTree_refutes n p hFree cert [(1, true)]
      hCert (chordEnvAgrees_singleton hp)

/-! ## Section D: Complete $N = 42$ and $N = 43$ Circulant Refutation Certificates -/

/-- Height-$21$, $2{,}627$-node ($357$-split, $358$-leaf) refutation tree for all $2^{21}$
circulants on $N = 42$ vertices. -/
def circulantFortyTwoCertTree : ChordCertTree :=
  (.branch 15
    (.branch 9
      (.branch 19
        (.branch 5
          (.unit false 14 7418757
          (.branch 7
            (.branch 20
              (.unit false 10 5304965
              (.branch 2
                (.unit false 11 8741570
                (.unit false 17 7168450
                (.unit true 3 7410563
                (.unit false 4 2388226
                (.unit true 18 7414660
                (.unit false 12 7939011
                (.unit false 13 7692738
                (.unit true 16 6873921
                (.unit false 21 6115650
                (.unit true 8 6640132
                (.contra false 10305858)))))))))))
                (.branch 4
                  (.unit false 8 7172612
                  (.branch 16
                    (.unit false 3 6910403
                    (.unit false 11 6877892
                    (.unit true 17 7410563
                    (.unit false 13 6886212
                    (.contra true 3715265)))))
                    (.unit true 12 7406466
                    (.unit true 18 8487944
                    (.unit false 6 6365958
                    (.contra true 4235778))))))
                  (.unit true 3 1060993
                  (.unit true 18 7414660
                  (.unit false 12 7939011
                  (.unit true 16 7406466
                  (.unit false 6 8750022
                  (.unit true 8 2121986
                  (.contra false 6910467))))))))))
              (.branch 8
                (.unit false 4 7172612
                (.branch 18
                  (.unit false 6 8750022
                  (.branch 10
                    (.unit false 16 8487944
                    (.unit true 2 7430530
                    (.unit false 3 2650434
                    (.unit false 17 7148162
                    (.unit false 13 6103685
                    (.contra true 7708929))))))
                    (.unit true 16 8479750
                    (.unit false 17 8754184
                    (.unit false 12 7959495
                    (.unit true 2 8479490
                    (.unit false 11 4764226
                    (.unit true 3 7410563
                    (.unit true 21 5853889
                    (.contra false 6115650))))))))))
                  (.unit true 2 6381826
                  (.unit true 10 7414660
                  (.unit false 3 2650434
                  (.unit false 17 7148162
                  (.unit true 11 7410563
                  (.unit false 16 9008071
                  (.unit true 21 5853441
                  (.unit false 13 6115970
                  (.contra true 4788481)))))))))))
                (.unit true 6 7422854
                (.unit false 18 8750022
                (.branch 4
                  (.branch 10
                    (.unit false 13 8745604
                    (.unit false 11 5042756
                    (.unit false 17 9515588
                    (.unit true 3 7410563
                    (.unit false 12 3182979
                    (.contra true 6607617))))))
                    (.unit true 2 8995458
                    (.unit false 3 2388226
                    (.unit false 11 2920706
                    (.unit true 17 7410563
                    (.unit true 21 5853889
                    (.contra false 6115586)))))))
                  (.unit true 10 7414660
                  (.unit true 16 6906372
                  (.unit false 3 6894211
                  (.unit false 13 7680838
                  (.unit false 17 8483847
                  (.unit true 11 7410563
                  (.unit true 21 6640132
                  (.contra false 6902405)))))))))))))
            (.unit true 21 7426951
            (.branch 6
              (.unit false 18 8750022
              (.unit false 12 7164678
              (.branch 4
                (.unit false 8 7172612
                (.branch 10
                  (.unit false 13 8745604
                  (.unit false 11 5042756
                  (.unit true 2 3723393
                  (.unit false 17 6115586
                  (.contra true 6607617)))))
                  (.unit true 16 8487944
                  (.unit true 17 6627841
                  (.unit false 2 6115586
                  (.unit true 20 8479490
                  (.unit false 13 6886212
                  (.unit true 11 3457153
                  (.contra false 8209348)))))))))
                (.unit true 10 7414660
                (.unit false 20 5304965
                (.unit true 2 6381826
                (.unit true 11 5841604
                (.unit false 16 6902405
                (.unit true 8 4243972
                (.unit false 17 6631938
                (.unit true 13 6873921
                (.contra false 6115842))))))))))))
              (.branch 8
                (.unit false 4 7172612
                (.branch 10
                  (.unit false 20 5304965
                  (.unit true 13 9494977
                  (.unit false 16 6902597
                  (.unit true 2 7430530
                  (.contra false 6091394)))))
                  (.unit true 18 7414660
                  (.unit true 3 10252545
                  (.unit false 12 7939011
                  (.unit true 13 3723713
                  (.unit false 16 6902597
                  (.unit true 2 7406466
                  (.unit true 20 8479750
                  (.contra false 6111554))))))))))
                (.unit true 20 7422854
                (.unit false 10 5304965
                (.unit true 2 9470081
                (.branch 18
                  (.unit false 4 6381826
                  (.unit true 3 2126081
                  (.contra false 6111554)))
                  (.unit true 4 7414660
                  (.unit false 17 6115586
                  (.contra true 6586817))))))))))))
          (.branch 4
            (.unit false 8 7172612
            (.branch 6
              (.unit false 18 8750022
              (.branch 13
                (.unit false 10 8745604
                (.unit true 16 8487944
                (.branch 2
                  (.unit false 17 5050626
                  (.unit true 7 6627841
                  (.contra false 9294210)))
                  (.branch 20
                    (.unit false 3 5845379
                    (.unit true 7 2650434
                    (.contra false 8733508)))
                    (.unit true 12 8479490
                    (.unit false 21 7164678
                    (.unit true 11 5853889
                    (.contra false 7943108))))))))
                (.branch 16
                  (.branch 12
                    (.unit false 3 3182979
                    (.unit true 10 9753091
                    (.unit false 20 8479750
                    (.unit false 2 10011010
                    (.unit true 17 10314050
                    (.contra false 9515652))))))
                    (.unit true 17 7938881
                    (.unit false 10 9515652
                    (.unit true 3 9753091
                    (.unit false 20 6644099
                    (.unit true 2 8479490
                    (.unit false 21 6115586
                    (.unit true 11 5853889
                    (.contra false 8720770)))))))))
                  (.unit true 10 8487944
                  (.unit true 21 6902597
                  (.unit false 12 7164678
                  (.unit true 17 7938881
                  (.contra false 6632068))))))))
              (.branch 2
                (.branch 11
                  (.unit false 20 8741570
                  (.unit true 14 7422854
                  (.unit false 13 3985666
                  (.branch 16
                    (.unit false 12 7406466
                    (.unit true 18 6365958
                    (.unit true 7 3436929
                    (.contra false 9220354))))
                    (.unit true 10 8479750
                    (.unit false 18 7414660
                    (.unit true 12 6365958
                    (.unit true 21 6902597
                    (.contra false 6116034)))))))))
                  (.branch 12
                    (.branch 16
                      (.unit false 14 7406466
                      (.unit true 20 7422854
                      (.unit false 18 6381826
                      (.unit true 3 3715459
                      (.unit false 7 6894019
                      (.unit true 21 7426951
                      (.unit false 17 6115586
                      (.contra true 6586817))))))))
                      (.unit true 10 9744769
                      (.unit false 20 8479490
                      (.unit true 14 7422854
                      (.unit false 18 7414660
                      (.unit false 13 8483652
                      (.contra true 7668421)))))))
                    (.unit true 18 6365958
                    (.unit false 20 6381826
                    (.unit true 14 7422854
                    (.unit false 10 7414660
                    (.contra true 3191169)))))))
                (.unit true 7 2125953
                (.unit true 3 10510529
                (.branch 16
                  (.unit false 10 6857155
                  (.unit false 12 6894019
                  (.unit true 20 8479490
                  (.contra false 6910403))))
                  (.branch 18
                    (.unit false 12 7939011
                    (.unit true 14 7406466
                    (.unit false 21 7426951
                    (.unit false 10 7414660
                    (.unit true 11 6902405
                    (.contra false 10019267))))))
                    (.unit true 10 8487944
                    (.unit true 17 6889601
                    (.unit true 20 6914562
                    (.contra false 9257603)))))))))))
            (.branch 6
              (.unit false 18 8750022
              (.branch 3
                (.unit false 12 3182979
                (.branch 17
                  (.branch 16
                    (.unit false 8 8754184
                    (.unit false 20 6644099
                    (.unit true 10 9003780
                    (.contra false 9515587))))
                    (.unit true 8 4243972
                    (.unit false 2 7180802
                    (.unit true 20 6381826
                    (.unit true 14 7406466
                    (.contra false 7422854))))))
                  (.unit true 13 7938881
                  (.branch 20
                    (.unit false 16 5845379
                    (.unit true 8 4243972
                    (.unit false 14 7422854
                    (.unit true 2 7406466
                    (.unit false 11 8741570
                    (.contra true 8196417))))))
                    (.unit true 2 6381826
                    (.branch 10
                      (.unit false 16 7668547
                      (.unit true 8 4243972
                      (.unit true 21 5853505
                      (.contra false 6115842))))
                      (.unit true 14 7414660
                      (.unit true 7 5837445
                      (.unit false 21 7426951
                      (.unit false 16 9241154
                      (.contra true 5853505)))))))))))
                (.unit true 2 1060993
                (.branch 8
                  (.unit false 17 7180802
                  (.branch 14
                    (.unit false 20 7422854
                    (.unit true 21 5853441
                    (.unit false 12 7164678
                    (.unit true 13 7938881
                    (.contra false 6115842)))))
                    (.unit true 11 7410563
                    (.unit false 20 8741570
                    (.unit true 21 5853441
                    (.unit false 12 7164678
                    (.unit true 13 7938881
                    (.contra false 6115842))))))))
                  (.unit true 7 2117889
                  (.branch 16
                    (.unit false 14 9241154
                    (.unit true 10 7414660
                    (.unit false 20 8479750
                    (.unit true 17 7442947
                    (.contra false 8483847)))))
                    (.unit true 12 4243972
                    (.unit true 10 8487944
                    (.unit false 20 8479490
                    (.unit false 21 7164678
                    (.contra true 10051841)))))))))))
              (.branch 2
                (.branch 11
                  (.unit false 20 8741570
                  (.branch 16
                    (.branch 14
                      (.unit false 12 7406466
                      (.unit true 18 6365958
                      (.unit false 7 4764226
                      (.unit true 13 3436929
                      (.contra false 6878018)))))
                      (.unit true 8 7422854
                      (.unit false 3 8991427
                      (.unit false 7 9008071
                      (.unit true 21 7426951
                      (.unit true 10 10252545
                      (.unit false 18 8487944
                      (.unit true 12 6365958
                      (.contra false 6116034)))))))))
                    (.unit true 10 8479750
                    (.branch 8
                      (.unit false 17 7180930
                      (.unit true 21 5853505
                      (.unit false 13 6115970
                      (.unit true 12 7934785
                      (.contra false 6116034)))))
                      (.unit true 12 4243972
                      (.unit false 21 6116034
                      (.unit true 13 6902597
                      (.unit false 17 7713538
                      (.contra true 5853505)))))))))
                  (.unit true 10 2908481
                  (.branch 12
                    (.unit false 20 8479490
                    (.branch 17
                      (.unit false 8 7127682
                      (.unit true 14 7422854
                      (.unit false 16 7406466
                      (.unit false 13 7713538
                      (.unit true 21 6902597
                      (.unit false 7 7426951
                      (.unit true 3 2117889
                      (.unit false 18 7939011
                      (.contra true 9265860)))))))))
                      (.unit true 16 5833413
                      (.unit false 14 7406466
                      (.contra true 9528005)))))
                    (.unit true 18 6365958
                    (.unit true 7 3174785
                    (.unit true 17 9748865
                    (.unit false 16 9249346
                    (.unit true 8 4243972
                    (.contra false 7148162)))))))))
                (.unit true 3 1060993
                (.unit true 8 2121986
                (.unit true 7 1859713
                (.unit true 10 9986177
                (.unit false 16 6894211
                (.branch 20
                  (.unit false 13 6083203
                  (.unit false 17 9257603
                  (.unit true 12 7934785
                  (.contra false 7955399))))
                  (.unit true 18 6381826
                  (.unit false 12 7939011
                  (.unit true 14 7406466
                  (.unit false 21 7426951
                  (.contra true 5791873)))))))))))))))
        (.branch 18
          (.unit false 6 8750022
          (.branch 20
            (.branch 2
              (.unit false 4 6381826
              (.unit false 11 8741570
              (.branch 7
                (.unit false 13 7692866
                (.branch 17
                  (.unit false 5 7168450
                  (.unit true 10 2908481
                  (.unit false 12 8479490
                  (.unit false 16 9249346
                  (.unit true 8 4243972
                  (.contra false 7148162))))))
                  (.unit true 10 7697028
                  (.unit false 12 8479490
                  (.contra true 7697476)))))
                (.branch 12
                  (.unit false 10 8479490
                  (.unit false 3 7939011
                  (.contra true 10252545)))
                  (.unit true 5 3174785
                  (.unit false 10 5304965
                  (.unit true 3 10252545
                  (.unit true 13 9490881
                  (.contra false 7684418)))))))))
              (.branch 4
                (.branch 13
                  (.unit false 5 5820996
                  (.unit false 16 6906692
                  (.unit false 11 8741700
                  (.unit true 10 9744769
                  (.unit false 14 7414660
                  (.unit true 12 7406466
                  (.unit false 3 7939011
                  (.unit true 8 10510529
                  (.contra false 9003780)))))))))
                  (.branch 7
                    (.unit false 11 5829316
                    (.branch 12
                      (.unit false 3 7939011
                      (.branch 8
                        (.unit false 16 4243972
                        (.unit true 10 7668547
                        (.contra false 9003780)))
                        (.unit true 5 10510529
                        (.unit false 10 5304965
                        (.unit true 16 7668547
                        (.unit true 17 6631938
                        (.unit true 21 6115970
                        (.contra false 6640196))))))))
                      (.unit true 10 3457153
                      (.unit false 14 7414660
                      (.contra true 3723393)))))
                    (.unit true 12 9490881
                    (.unit false 3 7939011
                    (.branch 8
                      (.unit false 16 4243972
                      (.unit true 10 7668547
                      (.contra false 9003780)))
                      (.unit true 5 2125953
                      (.unit false 10 5304965
                      (.unit true 16 7668547
                      (.unit false 11 8209348
                      (.contra true 9306305))))))))))
                (.unit true 3 1060993
                (.unit true 8 2121986
                (.unit false 12 7939011
                (.branch 7
                  (.branch 10
                    (.unit false 16 8487944
                    (.unit true 14 7406466
                    (.unit false 21 7426951
                    (.unit true 17 6115586
                    (.contra false 5313155)))))
                    (.unit true 5 9986177
                    (.unit true 16 10011010
                    (.unit false 17 8754184
                    (.unit true 21 6115586
                    (.unit false 13 6902597
                    (.contra true 6631810)))))))
                  (.unit true 5 1859713
                  (.unit false 10 5304965
                  (.unit true 13 9490881
                  (.unit true 16 10011010
                  (.unit false 17 8754184
                  (.unit true 21 6115586
                  (.contra false 6902597)))))))))))))
            (.branch 3
              (.unit false 12 7939011
              (.branch 11
                (.branch 7
                  (.branch 14
                    (.unit false 21 7426951
                    (.unit false 17 7410563
                    (.unit true 2 5853313
                    (.unit false 4 9220354
                    (.unit false 16 4764226
                    (.unit true 8 4243972
                    (.unit true 10 8479750
                    (.unit false 5 2650434
                    (.contra true 5853505)))))))))
                    (.unit true 8 7422854
                    (.unit false 16 7152323
                    (.unit true 2 7406466
                    (.unit true 10 8479750
                    (.unit false 5 2650434
                    (.unit false 17 7148162
                    (.contra true 6898049))))))))
                  (.unit true 13 9490881
                  (.branch 2
                    (.unit false 4 3985666
                    (.unit false 16 6878018
                    (.unit true 8 4243972
                    (.unit true 10 8479750
                    (.unit false 5 10264898
                    (.unit true 14 7959556
                    (.unit false 17 7410563
                    (.contra true 6058369))))))))
                    (.unit true 10 8479490
                    (.unit false 16 7668547
                    (.unit true 14 7406466
                    (.unit false 4 7414660
                    (.unit true 8 2121986
                    (.unit true 21 5853313
                    (.contra false 6378179))))))))))
                (.unit true 10 6079169
                (.unit true 8 8209153
                (.unit false 16 8487944
                (.branch 7
                  (.unit false 17 8491975
                  (.unit true 5 9748865
                  (.unit false 2 2650434
                  (.unit true 14 7406466
                  (.unit false 21 7426951
                  (.contra true 5853313))))))
                  (.unit true 5 3174785
                  (.unit true 13 9490881
                  (.contra false 9753091)))))))))
              (.branch 16
                (.branch 2
                  (.branch 14
                    (.unit false 12 7406466
                    (.unit false 7 4784706
                    (.unit true 13 9490881
                    (.unit false 11 6878018
                    (.unit true 10 6079169
                    (.unit false 4 7414660
                    (.unit false 8 8487944
                    (.contra true 2126081))))))))
                    (.unit true 8 7422854
                    (.unit false 17 8754184
                    (.contra true 6111619))))
                  (.unit true 4 1060993
                  (.unit true 21 5853313
                  (.unit true 17 6111425
                  (.unit false 8 8754184
                  (.unit true 14 7422854
                  (.unit false 7 7426951
                  (.unit false 10 7414660
                  (.unit true 12 8479490
                  (.unit true 5 2125953
                  (.contra false 6640196)))))))))))
                (.unit true 10 8479750
                (.unit true 4 6111489
                (.unit false 14 7414660
                (.unit true 8 7422854
                (.unit true 13 5845379
                (.unit true 17 6111619
                (.unit false 21 6640132
                (.unit true 7 7426951
                (.contra false 8491975)))))))))))))
          (.branch 17
            (.branch 5
              (.branch 20
                (.unit false 10 5304965
                (.branch 2
                  (.unit false 11 8741570
                  (.unit false 3 7168322
                  (.unit false 7 7168450
                  (.unit true 12 8205057
                  (.unit true 8 5026305
                  (.unit false 16 8754184
                  (.unit true 13 7668547
                  (.contra false 7967557))))))))
                  (.branch 8
                    (.unit false 16 8754184
                    (.branch 12
                      (.unit false 3 6636035
                      (.unit true 4 1060993
                      (.unit true 13 7668547
                      (.contra false 4510212))))
                      (.unit true 6 6365958
                      (.unit true 14 7406466
                      (.contra false 7422854)))))
                    (.unit true 16 8487944
                    (.branch 11
                      (.unit false 4 8209348
                      (.unit true 6 2121986
                      (.contra false 5833413)))
                      (.branch 13
                        (.unit false 4 6886212
                        (.unit true 3 1060993
                        (.unit true 6 2121986
                        (.unit false 12 3182979
                        (.unit true 14 7414660
                        (.unit true 7 8205057
                        (.contra false 6898502)))))))
                        (.unit true 12 3457153
                        (.unit true 21 6115970
                        (.unit false 6 7164678
                        (.unit true 4 2121986
                        (.contra false 6640196)))))))))))
                (.branch 12
                  (.branch 2
                    (.unit false 10 7148290
                    (.branch 14
                      (.unit false 16 7406466
                      (.unit true 6 8479750
                      (.unit false 3 3182979
                      (.unit true 13 7668547
                      (.contra false 7713666)))))
                      (.unit true 4 7414660
                      (.branch 6
                        (.unit false 21 7164678
                        (.unit true 7 7426951
                        (.unit true 11 5853889
                        (.contra false 2920706))))
                        (.unit true 8 7422854
                        (.unit false 16 4243972
                        (.contra true 8479750)))))))
                    (.unit true 4 6381826
                    (.unit true 21 5853313
                    (.unit false 6 7164678
                    (.unit false 16 6640196
                    (.unit true 8 6914562
                    (.unit false 13 6640132
                    (.unit true 3 5845379
                    (.contra false 8700419)))))))))
                  (.unit true 6 6365958
                  (.unit true 11 6386433
                  (.branch 2
                    (.unit false 4 4501890
                    (.unit true 3 6385921
                    (.unit false 14 7410563
                    (.unit true 10 7414660
                    (.unit false 8 2654530
                    (.unit true 16 4243972
                    (.contra false 7148226)))))))
                    (.unit true 4 6381826
                    (.unit true 10 8479490
                    (.unit true 21 5853313
                    (.contra false 6640260)))))))))
              (.branch 6
                (.branch 4
                  (.branch 8
                    (.unit false 2 2121986
                    (.unit false 16 8754184
                    (.branch 21
                      (.unit false 13 6640132
                      (.unit false 12 7164678
                      (.unit true 14 7406466
                      (.unit false 20 7422854
                      (.unit true 10 8479490
                      (.unit true 11 8179841
                      (.contra false 6640260)))))))
                      (.unit true 20 5853313
                      (.unit false 14 7422854
                      (.unit true 12 7406466
                      (.unit false 3 3182979
                      (.contra true 6115650))))))))
                    (.branch 11
                      (.branch 2
                        (.unit false 13 3985666
                        (.unit true 10 6103685
                        (.unit false 21 6640260
                        (.unit true 16 6902597
                        (.contra false 8720770)))))
                        (.branch 10
                          (.unit false 21 6640260
                          (.unit true 20 5853313
                          (.unit false 16 8479750
                          (.unit true 3 6115650
                          (.unit false 12 3182979
                          (.unit true 14 7406466
                          (.contra false 7410563)))))))
                          (.unit true 16 8487944
                          (.unit true 13 6103685
                          (.unit false 20 6886212
                          (.unit true 12 8479490
                          (.contra false 7672644)))))))
                      (.branch 12
                        (.unit false 3 3182979
                        (.unit false 21 7164678
                        (.unit true 16 5026307
                        (.unit false 13 7672644
                        (.unit true 10 9753091
                        (.unit false 20 8479750
                        (.unit true 2 5853313
                        (.contra false 10011010))))))))
                        (.unit true 13 6345473
                        (.unit true 7 8205057
                        (.unit true 20 8209153
                        (.unit false 2 7692866
                        (.unit false 16 6886212
                        (.unit true 14 7406466
                        (.contra false 9257798))))))))))
                  (.unit true 14 6369601
                  (.unit true 20 6385985
                  (.unit false 8 7422854
                  (.branch 7
                    (.unit false 21 7426951
                    (.unit false 13 9257798
                    (.unit true 16 6902597
                    (.unit false 10 8479750
                    (.contra true 6103685)))))
                    (.unit true 3 2117889
                    (.unit false 12 3182979
                    (.unit false 11 7410563
                    (.contra true 8205057)))))))))
                (.unit true 12 6365958
                (.unit true 4 6316353
                (.unit true 13 6369665
                (.unit false 2 7672066
                (.unit false 16 7672644
                (.branch 8
                  (.unit false 21 6640132
                  (.unit true 20 5853313
                  (.unit true 3 6115650
                  (.unit false 11 8733379
                  (.unit true 10 6902405
                  (.contra false 6615811))))))
                  (.unit true 10 8487944
                  (.unit true 7 2125953
                  (.unit true 3 10510529
                  (.unit true 20 6914562
                  (.contra false 5296771)))))))))))))
            (.branch 6
              (.branch 2
                (.branch 12
                  (.unit false 3 3182979
                  (.unit false 21 7164678
                  (.branch 20
                    (.unit false 11 8741570
                    (.unit false 10 8479490
                    (.unit true 14 7410563
                    (.unit false 16 7406466
                    (.unit false 8 7422854
                    (.contra true 8487944))))))
                    (.unit true 4 6385921
                    (.unit false 8 2121986
                    (.branch 16
                      (.unit false 14 7406466
                      (.unit true 7 7426951
                      (.unit true 11 7410563
                      (.unit false 5 2920706
                      (.contra true 7442947)))))
                      (.unit true 7 6918657
                      (.unit true 11 5845699
                      (.unit false 5 2920706
                      (.contra true 6636609))))))))))
                  (.branch 11
                    (.unit false 20 8741570
                    (.branch 4
                      (.unit false 8 2121986
                      (.unit false 13 3985666
                      (.unit true 5 7938881
                      (.unit false 7 2920706
                      (.unit true 10 6627841
                      (.contra false 10006914))))))
                      (.unit true 3 6385921
                      (.unit true 5 6385985
                      (.unit false 8 10256706
                      (.unit true 16 4243972
                      (.unit true 10 9003780
                      (.unit false 13 7668547
                      (.unit true 21 6640132
                      (.contra false 6902405))))))))))
                    (.unit true 13 6345473
                    (.unit true 7 8205057
                    (.unit true 20 6386433
                    (.contra false 7692866))))))
                (.unit true 16 5054593
                (.unit true 20 5320833
                (.unit false 10 8479750
                (.branch 7
                  (.unit false 13 9265990
                  (.branch 11
                    (.unit false 4 6877892
                    (.unit true 14 7414660
                    (.unit false 21 7426951
                    (.contra true 6115586))))
                    (.unit true 12 3457153
                    (.unit false 3 3182979
                    (.unit true 4 1060993
                    (.unit true 14 7410563
                    (.unit false 21 7426951
                    (.unit false 8 4243972
                    (.contra true 6115970)))))))))
                  (.unit true 8 6627841
                  (.unit false 14 7422854
                  (.unit true 4 7414660
                  (.unit false 12 4243972
                  (.unit true 11 8205057
                  (.unit true 5 3719618
                  (.contra false 8209348))))))))))))
              (.unit true 12 6365958
              (.unit true 2 6631553
              (.unit true 5 6652289
              (.unit true 7 6652353
              (.unit false 14 3707330
              (.unit false 20 9789890
              (.unit true 8 7422854
              (.unit true 3 6111619
              (.unit false 4 2388226
              (.unit true 10 7414660
              (.contra false 2650434)))))))))))))))
      (.branch 3
        (.branch 19
          (.branch 8
            (.unit false 4 7172612
            (.branch 11
              (.unit false 16 8991427
              (.branch 20
                (.unit false 14 5825219
                (.unit false 12 9003715
                (.unit true 2 7406466
                (.branch 17
                  (.unit false 5 6644034
                  (.unit true 10 10002753
                  (.contra false 7180930)))
                  (.unit true 13 6873921
                  (.branch 5
                    (.unit false 10 5304965
                    (.unit true 18 7414660
                    (.contra false 10305858)))
                    (.unit true 10 10002753
                    (.unit false 7 6083203
                    (.unit true 21 7426951
                    (.contra false 6115970))))))))))
                (.branch 13
                  (.branch 6
                    (.branch 5
                      (.unit false 2 10256706
                      (.unit true 18 6381826
                      (.contra false 7701189)))
                      (.branch 17
                        (.unit false 14 7410563
                        (.unit false 2 6631938
                        (.unit true 18 6381826
                        (.unit false 12 6365958
                        (.contra true 7406466)))))
                        (.unit true 21 5853505
                        (.unit false 18 6377859
                        (.unit true 2 6381826
                        (.contra false 6115842))))))
                    (.unit true 10 8479750
                    (.branch 18
                      (.unit false 5 9753091
                      (.unit false 21 6378179
                      (.unit true 17 5853505
                      (.unit false 14 7410563
                      (.unit true 7 7426951
                      (.contra false 8491975))))))
                      (.unit true 12 6365958
                      (.unit true 2 6381826
                      (.unit false 5 10264898
                      (.unit false 17 7127682
                      (.unit true 21 5853505
                      (.contra false 6115970)))))))))
                  (.unit true 17 6886212
                  (.unit false 14 7410563
                  (.unit true 7 8733508
                  (.unit true 18 6906692
                  (.unit false 12 7939011
                  (.unit true 2 7406466
                  (.unit false 6 6631938
                  (.unit true 10 8479750
                  (.contra false 7148162))))))))))))
              (.branch 20
                (.branch 5
                  (.unit false 10 5304965
                  (.branch 12
                    (.unit false 18 7939011
                    (.unit true 14 7414660
                    (.contra false 7954947)))
                    (.unit true 2 3190913
                    (.unit false 18 10305858
                    (.unit true 6 6365958
                    (.unit true 14 7414660
                    (.contra false 7422854)))))))
                  (.branch 6
                    (.unit false 14 7422854
                    (.unit true 10 10002753
                    (.unit false 16 8479750
                    (.branch 7
                      (.unit false 13 9228675
                      (.unit false 17 9257603
                      (.unit true 12 6873921
                      (.contra false 7955399))))
                      (.unit true 2 2920706
                      (.unit false 12 8479490
                      (.contra true 10010945)))))))
                    (.unit true 10 2646337
                    (.branch 7
                      (.unit false 17 9257603
                      (.unit true 12 9748865
                      (.contra false 7955399)))
                      (.unit true 2 1859713
                      (.unit false 12 8479490
                      (.contra true 3174785)))))))
                (.unit true 2 8741570
                (.branch 10
                  (.unit false 17 7180930
                  (.branch 5
                    (.unit false 7 2650434
                    (.unit false 6 2654530
                    (.unit true 18 6627777
                    (.unit false 12 7939011
                    (.unit false 16 8487944
                    (.unit true 13 7934785
                    (.contra false 10264898)))))))
                    (.branch 16
                      (.unit false 13 7668547
                      (.unit false 18 8487944
                      (.contra true 5820996)))
                      (.unit true 13 6886212
                      (.unit true 6 5833413
                      (.unit true 21 5853505
                      (.contra false 6115842)))))))
                  (.unit true 21 5853889
                  (.branch 6
                    (.unit false 18 6377859
                    (.unit true 14 7414660
                    (.unit false 7 7426951
                    (.unit false 17 7180802
                    (.unit true 16 6886017
                    (.unit false 12 7406466
                    (.unit true 13 6607617
                    (.contra false 6115842))))))))
                    (.unit true 16 8479750
                    (.unit true 5 2646337
                    (.unit false 13 6902597
                    (.unit true 18 8741700
                    (.contra false 6115650))))))))))))
            (.branch 17
              (.branch 2
                (.branch 20
                  (.unit false 5 6644034
                  (.unit false 6 6644930
                  (.branch 4
                    (.unit false 18 6381826
                    (.unit true 12 6365958
                    (.unit false 10 8479490
                    (.unit true 16 8487944
                    (.unit false 14 7406466
                    (.unit false 21 6115586
                    (.unit true 7 7426951
                    (.contra false 6894019))))))))
                    (.unit true 10 2646337
                    (.unit false 12 8479490
                    (.unit true 16 4243972
                    (.unit false 13 7668547
                    (.contra true 9998657))))))))
                  (.branch 4
                    (.unit false 21 6115586
                    (.unit false 13 5050626
                    (.unit true 12 5853761
                    (.unit false 18 7939011
                    (.branch 16
                      (.unit false 14 7406466
                      (.unit true 7 7426951
                      (.contra false 6894019)))
                      (.unit true 10 8487944
                      (.unit true 5 6902597
                      (.contra false 7148290))))))))
                    (.branch 12
                      (.unit false 18 7939011
                      (.branch 13
                        (.unit false 10 7713538
                        (.unit true 14 7414660
                        (.contra false 7713666)))
                        (.unit true 5 9998657
                        (.unit false 10 7148290
                        (.unit true 14 7414660
                        (.contra false 5050690))))))
                      (.unit true 16 4243972
                      (.branch 13
                        (.unit false 10 7668547
                        (.unit true 5 2658625
                        (.unit true 18 9003780
                        (.unit false 11 6878018
                        (.unit true 21 5853889
                        (.contra false 6115650))))))
                        (.unit true 5 9998657
                        (.unit true 21 5853761
                        (.unit false 18 6115650
                        (.unit true 10 9003780
                        (.unit false 11 6902405
                        (.contra true 8741700)))))))))))
                (.branch 7
                  (.branch 10
                    (.unit false 20 9257603
                    (.unit true 11 8741570
                    (.unit false 14 7410563
                    (.unit true 6 7422854
                    (.branch 13
                      (.unit false 16 7668547
                      (.unit true 12 7406466
                      (.contra false 6632198)))
                      (.branch 12
                        (.unit false 18 6365958
                        (.unit true 4 6381826
                        (.unit false 16 6857155
                        (.unit false 5 9507525
                        (.unit true 21 6902597
                        (.contra false 6640260))))))
                        (.unit true 16 7406466
                        (.unit false 4 6857155
                        (.unit true 18 6381826
                        (.unit false 21 6377859
                        (.contra true 5853761)))))))))))
                    (.unit true 11 2924673
                    (.unit false 14 7410563
                    (.unit true 18 8953985
                    (.unit false 12 7939011
                    (.unit true 20 8479490
                    (.unit true 16 7406466
                    (.unit true 4 3719426
                    (.contra false 6910403)))))))))
                  (.unit true 6 2392193
                  (.unit true 10 2658433
                  (.unit true 16 9212033
                  (.unit false 20 8479750
                  (.unit true 11 8741570
                  (.unit false 14 7410563
                  (.unit true 21 7426951
                  (.unit false 18 6377859
                  (.unit true 4 6381826
                  (.contra false 6640260))))))))))))
              (.unit true 16 8754184
              (.branch 10
                (.unit false 13 7668547
                (.branch 4
                  (.unit false 7 6857155
                  (.branch 6
                    (.unit false 20 8479750
                    (.branch 12
                      (.unit false 2 10011010
                      (.unit true 11 8741570
                      (.contra false 7943108)))
                      (.unit true 5 7967557
                      (.unit true 21 5853761
                      (.unit false 18 6377859
                      (.unit false 11 6902405
                      (.contra true 6607617)))))))
                    (.unit true 2 2392193
                    (.unit true 14 3703233
                    (.unit false 12 7406466
                    (.unit true 18 6365958
                    (.contra false 7414660)))))))
                  (.unit true 21 6640132
                  (.unit true 5 9998657
                  (.unit false 20 5304965
                  (.unit false 11 6902405
                  (.unit true 2 8741570
                  (.unit true 18 8741700
                  (.contra false 6115650)))))))))
                (.unit true 18 4760129
                (.unit false 12 7939011
                (.branch 2
                  (.branch 5
                    (.unit false 21 6115650
                    (.branch 13
                      (.unit false 11 6878018
                      (.unit true 20 5853889
                      (.contra false 5316930)))
                      (.unit true 4 6640132
                      (.unit false 20 6381826
                      (.contra true 5853761)))))
                    (.unit true 4 2658625
                    (.unit false 20 6381826
                    (.contra true 7955077))))
                  (.unit true 20 8479490
                  (.unit true 7 2658433
                  (.unit false 4 6910403
                  (.unit true 6 2121986
                  (.unit false 21 6377859
                  (.unit true 13 6640132
                  (.contra false 5845379))))))))))))))
          (.branch 18
            (.unit false 12 7939011
            (.branch 10
              (.branch 14
                (.unit false 4 7414660
                (.branch 8
                  (.unit false 16 8487944
                  (.branch 7
                    (.unit false 21 7426951
                    (.unit false 17 9245315
                    (.unit true 2 6115586
                    (.unit false 5 2650434
                    (.contra true 6640196)))))
                    (.unit true 11 7959236
                    (.unit false 17 7410563
                    (.unit true 13 7934785
                    (.unit false 5 9753091
                    (.unit false 21 6378179
                    (.contra true 6640196))))))))
                  (.unit true 16 4243972
                  (.unit false 13 7668547
                  (.unit true 5 9998657
                  (.unit false 20 5304965
                  (.unit true 11 8209153
                  (.unit false 17 7410563
                  (.unit true 21 6640132
                  (.contra false 6902405))))))))))
                (.unit true 5 7418757
                (.unit false 20 5304965
                (.branch 8
                  (.unit false 16 8487944
                  (.unit true 2 7406466
                  (.unit false 7 2650434
                  (.contra true 7959431))))
                  (.unit true 6 7422854
                  (.unit false 21 6377859
                  (.unit true 7 7426951
                  (.unit true 2 5853313
                  (.unit false 4 10252546
                  (.unit true 16 4243972
                  (.unit false 13 7668547
                  (.contra true 5853761))))))))))))
              (.branch 11
                (.branch 14
                  (.unit false 17 7410563
                  (.branch 7
                    (.unit false 21 7426951
                    (.unit false 4 10019267
                    (.unit true 2 6115586
                    (.branch 13
                      (.unit false 16 6878018
                      (.unit false 20 8209218
                      (.contra true 6906497)))
                      (.unit true 8 6640132
                      (.unit true 20 8733313
                      (.unit false 6 7422854
                      (.contra true 7697028))))))))
                    (.unit true 16 6886017
                    (.branch 13
                      (.unit false 2 6878018
                      (.unit true 8 2658433
                      (.contra false 7135939)))
                      (.unit true 6 9490881
                      (.unit false 21 6377859
                      (.unit true 20 8733313
                      (.unit false 8 7422854
                      (.unit true 4 6640132
                      (.unit false 2 6381826
                      (.contra true 2658433)))))))))))
                  (.unit true 5 7418757
                  (.branch 16
                    (.branch 13
                      (.unit false 2 6878018
                      (.unit true 20 8479490
                      (.unit false 8 4239875
                      (.unit true 7 2658433
                      (.unit true 4 3719426
                      (.contra false 5829316))))))
                      (.unit true 20 8733313
                      (.unit true 4 8483652
                      (.contra false 8209348))))
                    (.unit true 2 7406466
                    (.unit true 7 7959431
                    (.branch 20
                      (.unit false 17 7168322
                      (.unit true 13 6873921
                      (.contra false 7692738)))
                      (.unit true 6 8479750
                      (.unit true 13 8733313
                      (.contra false 7676613)))))))))
                (.unit true 2 3190913
                (.unit true 20 5288577
                (.unit false 4 6381826
                (.branch 5
                  (.unit false 17 7168322
                  (.branch 13
                    (.unit false 7 7692738
                    (.unit true 16 6886017
                    (.contra false 5316930)))
                    (.unit true 16 7934785
                    (.unit true 6 7697028
                    (.unit false 21 6377859
                    (.unit true 8 6640132
                    (.contra false 6914562)))))))
                  (.unit true 14 7418757
                  (.unit true 6 2646337
                  (.unit false 8 7422854
                  (.contra true 2658625)))))))))))
            (.branch 10
              (.branch 5
                (.unit false 20 5304965
                (.branch 2
                  (.branch 12
                    (.unit false 7 3174722
                    (.unit false 17 7148290
                    (.unit true 6 6652353
                    (.unit false 8 2654530
                    (.unit true 16 8754184
                    (.unit false 14 7406466
                    (.unit true 21 7426951
                    (.unit false 13 7668547
                    (.unit false 11 6902405
                    (.contra true 7684673))))))))))
                    (.unit true 6 6365958
                    (.unit true 11 6386433
                    (.unit false 8 2654530
                    (.branch 16
                      (.unit false 13 7668547
                      (.unit false 21 6902405
                      (.contra true 5853761)))
                      (.unit true 4 4243972
                      (.unit true 17 8754184
                      (.unit false 14 7410563
                      (.unit false 7 10252546
                      (.contra true 7959431))))))))))
                  (.unit true 4 6381826
                  (.unit true 11 8741570
                  (.unit true 21 5853313
                  (.unit false 16 6902405
                  (.unit true 17 5054593
                  (.unit false 14 7410563
                  (.unit true 7 4784706
                  (.unit false 8 10006979
                  (.unit true 6 7422854
                  (.contra false 6640260))))))))))))
                (.unit true 14 7418757
                (.branch 6
                  (.branch 20
                    (.unit false 8 7422854
                    (.unit false 16 8479750
                    (.unit true 17 8754184
                    (.unit false 11 7410563
                    (.unit false 7 5313155
                    (.contra true 6369793))))))
                    (.unit true 4 6385985
                    (.unit false 7 10002819
                    (.branch 2
                      (.unit false 8 2121986
                      (.branch 12
                        (.unit false 16 7406466
                        (.unit true 17 8754184
                        (.unit false 11 7410563
                        (.contra true 6369793))))
                        (.unit true 11 8205057
                        (.unit false 17 7410563
                        (.contra true 6361861)))))
                      (.unit true 11 8741570
                      (.unit false 17 7410563
                      (.contra true 5320833)))))))
                  (.unit true 12 6365958
                  (.unit true 4 6316353
                  (.unit true 13 6369665
                  (.unit true 17 6652289
                  (.contra false 7934787))))))))
              (.unit true 8 5022273
              (.unit true 20 5321345
              (.unit true 14 8729217
              (.unit false 6 7422854
              (.unit true 12 6365958
              (.unit false 7 9003911
              (.unit true 17 6652353
              (.unit false 11 7410563
              (.unit false 5 6636035
              (.unit true 4 2646337
              (.unit false 16 4243972
              (.contra true 9744769)))))))))))))))
        (.branch 4
          (.branch 19
            (.unit false 8 7172612
            (.branch 2
              (.branch 17
                (.unit false 21 6115586
                (.unit false 13 5050626
                (.branch 12
                  (.branch 16
                    (.unit false 14 7406466
                    (.unit true 7 7426951
                    (.unit false 11 7959236
                    (.branch 5
                      (.unit false 10 9748930
                      (.unit true 20 5853889
                      (.contra false 7168450)))
                      (.unit true 6 3715459
                      (.unit false 18 6365958
                      (.unit false 10 10011010
                      (.contra true 9753091))))))))
                    (.unit true 10 7668547
                    (.unit true 5 6902597
                    (.contra false 7148290))))
                  (.unit true 18 6378243
                  (.unit false 20 6381826
                  (.contra true 5853761))))))
                (.unit true 16 8754184
                (.branch 12
                  (.unit false 14 7406466
                  (.unit true 11 7410563
                  (.contra false 7943108)))
                  (.unit true 6 3182979
                  (.branch 20
                    (.unit false 18 6381826
                    (.unit false 10 8479750
                    (.contra true 4760129)))
                    (.unit true 5 6636035
                    (.unit true 11 8962625
                    (.unit false 13 8188162
                    (.unit true 21 5853761
                    (.unit false 10 6902405
                    (.contra true 7918209)))))))))))
              (.branch 10
                (.branch 6
                  (.branch 16
                    (.unit false 20 8479750
                    (.unit true 11 8741570
                    (.unit false 13 9532036
                    (.unit false 12 7943108
                    (.unit true 21 5853761
                    (.unit false 5 6902405
                    (.unit true 17 10314050
                    (.contra false 6640260))))))))
                    (.unit true 17 8754184
                    (.unit false 13 7697028
                    (.branch 11
                      (.unit false 21 6640260
                      (.unit true 5 6902597
                      (.unit false 20 5304965
                      (.unit false 12 9507525
                      (.contra true 5853761)))))
                      (.unit true 20 8741570
                      (.unit false 5 5304965
                      (.contra true 4239875)))))))
                  (.unit true 12 3182979
                  (.unit true 7 2392193
                  (.unit true 5 10510529
                  (.unit false 20 5304965
                  (.unit true 11 8741570
                  (.unit true 14 7422854
                  (.unit false 18 7414660
                  (.unit true 16 6914562
                  (.contra false 7959236))))))))))
                (.unit true 7 2658433
                (.unit true 11 2924673
                (.unit true 18 8953985
                (.unit false 20 5829316
                (.unit true 12 8479490
                (.contra false 9269956)))))))))
            (.branch 20
              (.branch 10
                (.unit false 5 5304965
                (.unit true 14 7418757
                (.unit false 18 7414660
                (.branch 6
                  (.unit false 8 7422854
                  (.unit false 16 8479750
                  (.unit true 17 8754184
                  (.unit true 11 5026307
                  (.unit false 21 6640260
                  (.unit true 12 6378243
                  (.unit false 2 8479490
                  (.contra true 6115650))))))))
                  (.unit true 12 6365958
                  (.unit false 2 8479490
                  (.unit true 17 6631553
                  (.unit true 8 10510529
                  (.unit false 16 4243972
                  (.unit true 13 6369665
                  (.unit false 21 6640132
                  (.contra true 6115650))))))))))))
                (.branch 18
                  (.unit false 2 6381826
                  (.branch 7
                    (.unit false 11 5829316
                    (.unit true 8 2924673
                    (.unit true 12 3190913
                    (.unit false 6 6365958
                    (.unit false 16 4243972
                    (.unit true 5 9744769
                    (.contra false 7160581)))))))
                    (.unit true 8 2658433
                    (.unit true 16 6894211
                    (.unit false 12 4243972
                    (.contra true 8691905))))))
                  (.unit true 8 5022273
                  (.unit true 14 8729217
                  (.unit false 6 7422854
                  (.unit true 12 6365958
                  (.unit false 16 4243972
                  (.unit true 13 7668547
                  (.unit true 7 6894211
                  (.contra false 7693191))))))))))
              (.branch 10
                (.branch 2
                  (.branch 12
                    (.branch 17
                      (.unit false 13 7672066
                      (.unit false 8 7127682
                      (.unit false 5 7148290
                      (.unit true 14 7418757
                      (.unit false 16 7406466
                      (.unit false 18 7414660
                      (.unit true 21 6902597
                      (.unit true 6 6369665
                      (.contra false 7127426)))))))))
                      (.branch 14
                        (.unit false 16 7406466
                        (.unit true 8 8754184
                        (.contra false 3719426)))
                        (.unit true 6 6111619
                        (.unit false 8 2121986
                        (.unit true 16 8754184
                        (.contra false 10011010))))))
                    (.unit true 6 3182979
                    (.unit false 8 2121986
                    (.unit true 11 8209153
                    (.branch 13
                      (.unit false 17 4518146
                      (.unit true 16 8754184
                      (.contra false 8188162)))
                      (.unit true 21 5853761
                      (.unit false 17 6640260
                      (.unit true 16 8754184
                      (.unit false 5 6902405
                      (.contra true 6636035))))))))))
                  (.unit true 11 8741570
                  (.unit true 21 5853313
                  (.unit true 17 6111425
                  (.unit false 6 6640260
                  (.unit true 12 3182979
                  (.branch 8
                    (.unit false 16 4243972
                    (.unit false 13 6640132
                    (.contra true 5845379)))
                    (.unit true 14 7422854
                    (.unit false 7 7426951
                    (.contra true 2392193))))))))))
                (.unit true 11 5288577
                (.unit true 18 5321345
                (.unit true 13 8733313
                (.branch 2
                  (.unit false 17 4518146
                  (.unit false 16 8188162
                  (.unit true 6 8479750
                  (.unit false 8 2121986
                  (.contra true 8754184)))))
                  (.unit true 12 8479490
                  (.unit false 6 6365958
                  (.unit true 16 8479750
                  (.unit false 8 4243972
                  (.unit true 14 7422854
                  (.unit true 21 5853313
                  (.unit false 7 7426951
                  (.contra true 2392193)))))))))))))))
          (.unit true 2 1060993
          (.branch 5
            (.branch 10
              (.unit false 20 5304965
              (.branch 12
                (.unit false 17 7148290
                (.branch 16
                  (.unit false 14 7406466
                  (.unit true 11 7410563
                  (.unit false 21 6902405
                  (.unit true 18 5853441
                  (.unit false 6 6365958
                  (.unit true 8 7422854
                  (.contra false 8487944)))))))
                  (.unit true 8 8754184
                  (.unit true 19 6111489
                  (.unit true 13 6886212
                  (.unit false 18 6103685
                  (.unit true 21 5853441
                  (.contra false 6091394))))))))
                (.unit true 6 3182979
                (.branch 8
                  (.branch 19
                    (.unit false 17 7180802
                    (.branch 13
                      (.unit false 18 6103685
                      (.unit true 21 6378243
                      (.contra false 6115842)))
                      (.unit true 16 7934785
                      (.unit false 18 8487944
                      (.unit true 21 6378243
                      (.unit false 11 6902405
                      (.contra true 6607617)))))))
                    (.unit true 16 6111489
                    (.unit false 18 8487944
                    (.contra true 6385921))))
                  (.unit true 16 4243972
                  (.unit true 11 8962305
                  (.unit false 21 6902405
                  (.unit true 18 6378243
                  (.unit false 13 6878018
                  (.contra true 5853761))))))))))
              (.branch 13
                (.branch 7
                  (.unit false 20 7692738
                  (.branch 19
                    (.branch 12
                      (.unit false 14 9757122
                      (.unit true 18 7414660
                      (.unit false 6 6365958
                      (.unit true 8 7422854
                      (.unit true 16 8479750
                      (.contra false 7959495))))))
                      (.unit true 6 3182979
                      (.branch 8
                        (.unit false 21 6115842
                        (.unit true 11 5853889
                        (.contra false 3985858)))
                        (.unit true 16 4243972
                        (.unit true 18 9003780
                        (.unit false 11 6878018
                        (.contra true 8962305)))))))
                    (.unit true 16 6111489
                    (.unit true 18 6385921
                    (.unit true 11 5288577
                    (.contra false 6878018))))))
                  (.unit true 6 10252545
                  (.branch 14
                    (.branch 16
                      (.unit false 11 7402306
                      (.unit true 8 10256641
                      (.unit false 20 7422854
                      (.unit true 21 5853889
                      (.contra false 6902597)))))
                      (.unit true 17 6886017
                      (.unit false 12 7713666
                      (.unit true 8 4243972
                      (.unit false 20 7422854
                      (.unit true 19 6111489
                      (.contra false 7180802)))))))
                    (.unit true 18 7414660
                    (.unit false 12 6365958
                    (.unit true 11 3711427
                    (.unit false 16 6878018
                    (.unit true 8 4243972
                    (.unit true 17 6886017
                    (.unit false 19 6631938
                    (.contra true 6857155)))))))))))
                (.unit true 16 7668547
                (.branch 14
                  (.unit false 12 7406466
                  (.unit true 6 3182979
                  (.unit true 20 8704257
                  (.unit false 8 7422854
                  (.contra true 9048321)))))
                  (.unit true 18 7414660
                  (.unit true 6 3711233
                  (.unit false 12 6365958
                  (.contra true 3723521))))))))
            (.unit true 8 2380033
            (.branch 10
              (.branch 17
                (.unit false 12 7127682
                (.unit true 6 3182979
                (.unit false 19 7180802
                (.unit true 14 7418757
                (.unit false 20 7422854
                (.unit true 16 6111489
                (.contra false 4235778)))))))
                (.branch 12
                  (.unit false 20 8479490
                  (.branch 18
                    (.unit false 6 6365958
                    (.unit false 16 8487944
                    (.unit true 19 6111489
                    (.unit true 13 6886212
                    (.unit true 11 5833413
                    (.unit true 21 5853505
                    (.contra false 6115970)))))))
                    (.unit true 19 6385921
                    (.unit true 13 5820996
                    (.unit true 21 5853441
                    (.unit false 6 6115842
                    (.unit false 11 6115970
                    (.unit true 14 7410563
                    (.unit false 7 7426951
                    (.contra true 6627777))))))))))
                  (.unit true 6 3182979
                  (.branch 16
                    (.unit false 20 8479750
                    (.unit false 18 8487944
                    (.unit true 21 6378243
                    (.unit true 19 6385921
                    (.unit true 13 7938881
                    (.contra false 6115842))))))
                    (.unit true 13 7934785
                    (.unit true 21 6640196
                    (.unit false 19 6115842
                    (.unit true 14 7418757
                    (.unit false 7 7426951
                    (.contra true 6894019))))))))))
              (.unit true 6 2646337
              (.unit true 14 10002753
              (.unit false 20 7422854
              (.branch 19
                (.unit false 17 7180802
                (.branch 13
                  (.unit false 21 6115842
                  (.unit true 11 5853889
                  (.unit false 16 7402306
                  (.contra true 5853505))))
                  (.unit true 16 7668547
                  (.unit false 12 7406466
                  (.contra true 8704257)))))
                (.unit true 16 6111489
                (.unit true 18 6385921
                (.unit true 11 5288577
                (.unit true 13 8733313
                (.contra false 6878018))))))))))))))))
    (.branch 13
      (.branch 16
        (.branch 3
          (.unit false 10 7668547
          (.branch 5
            (.branch 8
              (.unit false 21 6902597
              (.unit false 11 4239875
              (.unit true 20 5853889
              (.branch 17
                (.unit false 9 8754184
                (.unit false 2 10314050
                (.unit true 12 3190913
                (.contra false 6636035))))
                (.branch 4
                  (.unit false 12 4243972
                  (.branch 9
                    (.unit false 18 9753092
                    (.unit true 6 6365958
                    (.unit false 14 7422854
                    (.unit true 7 7426951
                    (.contra false 8733508)))))
                    (.unit true 6 7164678
                    (.unit false 2 2121986
                    (.contra true 3190913)))))
                  (.unit true 6 6640260
                  (.unit false 14 7422854
                  (.contra true 8450753))))))))
              (.branch 7
                (.branch 9
                  (.branch 4
                    (.unit false 2 2388226
                    (.unit false 20 8733508
                    (.unit true 12 8479490
                    (.contra false 4243907))))
                    (.unit true 19 7172612
                    (.unit false 14 7418757
                    (.unit true 18 7414660
                    (.branch 6
                      (.unit false 12 6365958
                      (.unit true 2 3719426
                      (.unit false 11 4764226
                      (.unit false 20 9265730
                      (.unit true 21 5853889
                      (.contra false 6115650))))))
                      (.unit true 2 2121986
                      (.unit true 20 7422854
                      (.contra false 9265730))))))))
                  (.branch 18
                    (.branch 11
                      (.unit false 2 8201026
                      (.unit false 6 7668421
                      (.unit true 4 2121986
                      (.unit false 14 10019267
                      (.unit true 20 7422854
                      (.contra false 9265860))))))
                      (.unit true 2 2924673
                      (.branch 19
                        (.unit false 21 6115650
                        (.unit true 20 5853889
                        (.unit false 4 6381826
                        (.unit false 17 6644034
                        (.unit false 6 5845379
                        (.contra true 6640260))))))
                        (.unit true 4 7172612
                        (.unit false 20 6381826
                        (.contra true 5288577))))))
                    (.unit true 6 8750022
                    (.unit true 2 8953985
                    (.unit true 17 4760129
                    (.unit true 19 5022273
                    (.unit false 20 6644034
                    (.unit false 4 6631810
                    (.unit true 14 7414660
                    (.unit false 12 7406466
                    (.contra true 9003780)))))))))))
                (.branch 17
                  (.branch 14
                    (.unit false 11 7410563
                    (.branch 9
                      (.unit false 19 7418757
                      (.unit true 4 7172612
                      (.unit false 18 4772420
                      (.unit true 12 8205057
                      (.contra false 7672644)))))
                      (.unit true 2 2658433
                      (.branch 19
                        (.unit false 20 6644034
                        (.unit true 21 5853889
                        (.contra false 5583170)))
                        (.unit true 4 7172612
                        (.unit true 18 5022273
                        (.unit false 20 6381826
                        (.contra true 5288577))))))))
                    (.unit true 6 3965377
                    (.unit true 20 9236993
                    (.unit false 19 5845379
                    (.unit true 4 7172612
                    (.unit false 9 6886212
                    (.unit true 2 2658433
                    (.unit false 18 6381826
                    (.contra true 5022273)))))))))
                  (.unit true 18 6627841
                  (.unit true 2 7148162
                  (.unit true 20 8479687
                  (.unit false 4 6381826
                  (.unit true 19 7172612
                  (.unit false 6 5845379
                  (.unit true 14 3965377
                  (.unit false 12 7406466
                  (.unit false 9 7418757
                  (.unit true 21 7164678
                  (.contra false 6115650))))))))))))))
            (.unit true 20 5304965
            (.branch 6
              (.unit false 19 5845379
              (.branch 9
                (.unit false 12 3182979
                (.unit false 7 9265990
                (.branch 17
                  (.unit false 8 8754184
                  (.unit true 4 7172612
                  (.contra false 6886212)))
                  (.unit true 2 9748930
                  (.unit false 11 8741570
                  (.unit true 18 8205057
                  (.unit false 4 6381826
                  (.unit true 8 7172612
                  (.contra false 6914562)))))))))
                (.unit true 14 7418757
                (.unit false 8 7422854
                (.unit true 4 7172612
                (.unit true 18 5022273
                (.unit false 2 6381826
                (.unit true 7 2658433
                (.contra false 6898502)))))))))
              (.branch 4
                (.branch 9
                  (.unit false 17 6886212
                  (.unit false 7 8733508
                  (.unit false 18 6906692
                  (.unit true 12 6365958
                  (.unit false 8 4243972
                  (.contra true 6586817))))))
                  (.unit true 18 8750022
                  (.unit false 2 6381826
                  (.branch 7
                    (.unit false 19 6910403
                    (.unit true 14 7418757
                    (.unit false 21 7426951
                    (.unit true 12 7164678
                    (.unit false 8 4243972
                    (.unit true 11 2924673
                    (.contra false 10019267)))))))
                    (.unit true 8 2125953
                    (.unit false 12 4243972
                    (.contra true 9728129)))))))
                (.unit true 2 9986177
                (.unit true 9 2646337
                (.unit false 11 8741570
                (.contra true 2908481)))))))))
          (.branch 12
            (.branch 4
              (.unit false 8 4243972
              (.branch 14
                (.unit false 2 7406466
                (.branch 7
                  (.unit false 21 7426951
                  (.unit false 19 7959556
                  (.unit true 20 5853313
                  (.unit false 9 8733508
                  (.unit false 10 7971716
                  (.unit true 11 2924673
                  (.unit true 18 8953985
                  (.contra false 5841604))))))))
                  (.branch 10
                    (.unit false 18 7414660
                    (.unit false 20 7971716
                    (.unit true 17 6627521
                    (.unit false 9 7672644
                    (.unit true 6 8750022
                    (.unit false 19 7697028
                    (.contra true 6328449)))))))
                    (.unit true 9 2658433
                    (.unit true 17 7148162
                    (.contra false 7672644))))))
                (.branch 6
                  (.unit false 18 6365958
                  (.branch 10
                    (.unit false 20 8479750
                    (.unit true 7 9236993
                    (.unit false 2 10011010
                    (.unit false 19 9532036
                    (.unit true 21 5853313
                    (.unit true 17 5320833
                    (.unit true 11 5825219
                    (.contra false 5575300))))))))
                    (.branch 17
                      (.unit false 9 7672644
                      (.unit true 2 8953985
                      (.unit true 19 5022273
                      (.contra false 6631810))))
                      (.unit true 11 7410563
                      (.unit true 7 6627841
                      (.unit true 9 4760129
                      (.unit false 2 3453186
                      (.contra true 7413953))))))))
                  (.unit true 20 7422854
                  (.unit true 7 3965377
                  (.unit false 9 8733508
                  (.unit true 18 8750022
                  (.unit false 2 6381826
                  (.unit true 5 10510529
                  (.unit false 11 9265860
                  (.unit true 17 7410563
                  (.contra false 7672581))))))))))))
              (.unit true 2 1060993
              (.unit false 14 7406466
              (.branch 18
                (.unit false 6 6365958
                (.branch 8
                  (.unit false 10 8487944
                  (.unit true 7 10252545
                  (.branch 5
                    (.unit false 11 8201026
                    (.unit true 17 7410563
                    (.contra false 7672581)))
                    (.unit true 20 5304965
                    (.unit true 9 2646337
                    (.contra false 9265730))))))
                  (.unit true 19 7172612
                  (.unit true 20 7422854
                  (.unit true 7 2126081
                  (.unit false 9 9265730
                  (.unit true 5 2380033
                  (.unit false 11 8201026
                  (.unit true 17 7410563
                  (.contra false 6361861))))))))))
                (.unit true 10 7414660
                (.unit false 20 8479490
                (.unit true 19 6385921
                (.branch 7
                  (.unit false 6 9253638
                  (.unit true 8 7422854
                  (.unit true 9 8750022
                  (.unit false 17 8754184
                  (.unit true 11 7410563
                  (.unit true 21 6377859
                  (.contra false 6115970)))))))
                  (.unit true 21 7426951
                  (.unit true 8 9236993
                  (.unit true 11 10019267
                  (.contra false 6115970))))))))))))
            (.unit true 18 7939011
            (.branch 2
              (.branch 11
                (.unit false 5 8201026
                (.unit false 20 6914882
                (.unit true 10 5304965
                (.unit false 8 8487944
                (.unit true 17 6636035
                (.unit true 7 7160581
                (.unit false 9 4764226
                (.unit true 6 3182979
                (.contra false 8225606)))))))))
                (.branch 8
                  (.unit false 10 8487944
                  (.branch 20
                    (.unit false 4 6381826
                    (.unit false 6 6914562
                    (.unit true 9 3182979
                    (.unit false 17 8754184
                    (.unit true 14 7410563
                    (.unit true 7 10252545
                    (.contra false 4784706)))))))
                    (.unit true 5 5304965
                    (.unit true 21 5853889
                    (.contra false 6902597)))))
                  (.branch 4
                    (.unit false 20 6381826
                    (.unit true 19 8209153
                    (.branch 14
                      (.unit false 10 7414660
                      (.unit true 5 5304965
                      (.unit true 21 5853889
                      (.contra false 6103298))))
                      (.unit true 17 7410563
                      (.unit true 6 7422854
                      (.contra false 6631810))))))
                    (.unit true 7 10256641
                    (.unit true 14 3981569
                    (.unit false 9 4784706
                    (.contra true 9040129)))))))
              (.unit true 4 1060993
              (.branch 20
                (.unit false 9 6906692
                (.unit true 6 3182979
                (.unit false 10 8479750
                (.unit true 11 3190913
                (.unit false 7 9265860
                (.unit true 8 2658433
                (.unit false 14 7422854
                (.unit true 21 7426951
                (.unit false 5 6902597
                (.contra true 3174722))))))))))
                (.unit true 10 8479490
                (.unit false 14 7414660
                (.unit false 8 8487944
                (.unit true 6 7422854
                (.unit false 19 9532036
                (.contra true 6090945))))))))))))
        (.branch 17
          (.branch 11
            (.branch 7
              (.branch 18
                (.unit false 6 8225606
                (.branch 14
                  (.unit false 3 7410563
                  (.unit false 4 9249476
                  (.unit true 2 1060993
                  (.unit false 20 8209218
                  (.unit true 10 8479750
                  (.contra false 8225671))))))
                  (.branch 20
                    (.unit false 2 8209218
                    (.unit true 12 7406466
                    (.unit false 4 9265860
                    (.unit true 3 1060993
                    (.unit true 8 2121986
                    (.unit false 5 6636035
                    (.unit true 10 9986177
                    (.contra false 5296771))))))))
                    (.unit true 8 7422854
                    (.unit true 10 8479750
                    (.branch 5
                      (.unit false 3 9753091
                      (.unit false 12 9245317
                      (.unit true 2 7406466
                      (.unit true 9 3182979
                      (.unit false 4 2920706
                      (.unit true 19 6111489
                      (.contra false 6103685)))))))
                      (.unit true 21 5853569
                      (.unit false 4 6640132
                      (.unit true 2 7430530
                      (.unit false 19 6115970
                      (.contra true 5267777)))))))))))
                (.branch 3
                  (.unit false 14 7410563
                  (.branch 10
                    (.unit false 20 5296771
                    (.branch 6
                      (.unit false 4 3449219
                      (.unit true 2 6381826
                      (.unit true 8 6906372
                      (.unit false 5 2650434
                      (.unit true 19 6369601
                      (.contra false 6631938))))))
                      (.unit true 8 7422854
                      (.unit true 9 8750022
                      (.branch 2
                        (.unit false 4 3453186
                        (.unit false 5 2650434
                        (.unit true 19 6316353
                        (.contra false 5026370))))
                        (.unit true 4 6381826
                        (.unit false 21 6640132
                        (.contra true 5832833))))))))
                    (.unit true 4 7414660
                    (.unit true 8 8487944
                    (.branch 6
                      (.unit false 2 2121986
                      (.unit true 12 7406466
                      (.unit false 9 3182979
                      (.unit true 19 8729217
                      (.contra false 9007812)))))
                      (.unit true 12 6365958
                      (.unit true 9 8750022
                      (.unit true 20 8479750
                      (.contra false 8733379)))))))))
                  (.unit true 12 7939011
                  (.branch 19
                    (.unit false 6 6632198
                    (.unit true 9 8750022
                    (.unit true 21 6377859
                    (.unit false 14 7426951
                    (.branch 2
                      (.unit false 20 8741570
                      (.unit true 8 7422854
                      (.unit true 10 8479750
                      (.contra false 6115970))))
                      (.unit true 4 1060993
                      (.unit false 8 6640132
                      (.unit true 20 7422854
                      (.unit true 10 8487944
                      (.contra false 8745796))))))))))
                    (.branch 4
                      (.branch 8
                        (.unit false 21 6640132
                        (.unit true 6 6377859
                        (.unit false 2 2121986
                        (.contra true 7176385))))
                        (.unit true 2 7155905
                        (.unit false 9 3453186
                        (.contra true 7176769))))
                      (.unit true 2 1060993
                      (.unit true 8 7172612
                      (.unit true 20 6111489
                      (.unit false 9 8741570
                      (.unit false 10 8479490
                      (.unit true 14 7414660
                      (.unit false 6 7422854
                      (.contra true 8750022)))))))))))))
              (.branch 8
                (.branch 14
                  (.unit false 3 7410563
                  (.branch 6
                    (.unit false 20 7422854
                    (.unit false 19 8229766
                    (.unit true 4 6111489
                    (.unit false 2 2121986
                    (.unit true 21 5853313
                    (.contra false 6640132))))))
                    (.branch 4
                      (.unit false 21 6640132
                      (.unit true 18 6377859
                      (.unit false 10 7414660
                      (.unit true 20 8479750
                      (.unit false 2 6381826
                      (.unit false 9 8741700
                      (.contra true 9478337)))))))
                      (.unit true 2 1060993
                      (.unit true 10 10252545
                      (.branch 19
                        (.unit false 21 6115970
                        (.unit true 18 6377859
                        (.unit false 20 8995458
                        (.unit false 5 6103685
                        (.contra true 5853569)))))
                        (.unit true 20 6111489
                        (.unit false 9 8741570
                        (.unit false 12 8479490
                        (.contra true 3182979))))))))))
                  (.unit true 21 7426951
                  (.unit false 4 6640132
                  (.branch 19
                    (.branch 2
                      (.unit false 6 6631938
                      (.unit false 10 6115970
                      (.unit true 18 7414660
                      (.unit true 20 8479750
                      (.unit true 3 10252545
                      (.contra false 6378306))))))
                      (.unit true 3 1060993
                      (.unit true 12 7406466
                      (.unit false 20 9003715
                      (.unit true 18 6381826
                      (.unit false 6 6365958
                      (.contra true 7430530)))))))
                    (.unit true 12 7959556
                    (.branch 20
                      (.unit false 5 7967557
                      (.unit true 9 7418757
                      (.unit false 2 8741570
                      (.unit true 3 1060993
                      (.contra false 8733379)))))
                      (.unit true 3 6111489
                      (.unit true 5 7160129
                      (.unit false 18 7938885
                      (.unit true 2 6381826
                      (.unit true 10 7414660
                      (.contra false 10264898))))))))))))
                (.unit true 9 4231681
                (.unit true 14 4256257
                (.unit false 3 7410563
                (.unit true 19 9241089
                (.unit false 5 7418757
                (.unit true 4 2117889
                (.unit false 10 8483652
                (.unit true 20 5304965
                (.unit false 2 8741570
                (.contra true 2650434))))))))))))
            (.branch 12
              (.branch 5
                (.branch 8
                  (.unit false 4 7672580
                  (.unit false 18 7938885
                  (.unit false 20 7967557
                  (.unit true 2 6381826
                  (.unit true 7 5829316
                  (.unit false 10 9748930
                  (.unit true 14 7414660
                  (.unit false 21 7426951
                  (.contra true 5853889)))))))))
                  (.branch 7
                    (.unit false 18 7672581
                    (.unit true 10 8487944
                    (.unit false 2 9748930
                    (.unit false 20 5837445
                    (.unit true 4 6381826
                    (.unit true 9 8741570
                    (.unit true 6 6914562
                    (.unit false 3 3182979
                    (.unit true 19 5845699
                    (.contra false 7697028))))))))))
                    (.unit true 9 4231681
                    (.unit true 14 4256257
                    (.unit false 19 7418757
                    (.contra true 9241089))))))
                (.unit true 10 7144129
                (.branch 20
                  (.unit false 2 8479490
                  (.branch 3
                    (.unit false 7 5296771
                    (.branch 9
                      (.unit false 6 3182979
                      (.unit true 8 2125953
                      (.contra false 8471299)))
                      (.unit true 8 9212033
                      (.unit true 4 2920706
                      (.unit false 21 6640132
                      (.unit true 14 7426951
                      (.contra false 6624067)))))))
                    (.unit true 4 1060993
                    (.branch 8
                      (.unit false 21 6640132
                      (.unit false 18 9003780
                      (.unit true 6 6377859
                      (.unit false 19 7697028
                      (.contra true 6115650)))))
                      (.unit true 6 10510529
                      (.unit true 19 5026307
                      (.contra false 7697028)))))))
                  (.unit true 4 8209348
                  (.unit true 6 7144133
                  (.unit false 19 7697028
                  (.branch 8
                    (.unit false 2 2121986
                    (.unit true 21 5853313
                    (.contra false 6640132)))
                    (.unit true 7 9241089
                    (.unit false 3 3449219
                    (.contra true 5026307))))))))))
              (.unit true 10 7127745
              (.unit true 4 7144193
              (.unit true 14 7451393
              (.unit false 18 7414660
              (.unit true 6 6365958
              (.unit true 3 7939011
              (.unit false 7 3449219
              (.unit true 19 8205057
              (.contra false 7697028)))))))))))
          (.branch 10
            (.branch 2
              (.branch 8
                (.branch 4
                  (.unit false 6 2121986
                  (.branch 18
                    (.unit false 20 6381826
                    (.unit false 14 7414660
                    (.branch 5
                      (.unit false 3 10264898
                      (.unit true 19 6111619
                      (.contra false 6103685)))
                      (.unit true 11 5833413
                      (.unit true 21 5853569
                      (.unit false 19 6115970
                      (.contra true 6898049)))))))
                    (.unit true 12 6365958
                    (.unit false 20 8479490
                    (.unit true 9 8750022
                    (.unit false 14 3719426
                    (.branch 5
                      (.unit false 3 10264898
                      (.unit true 11 7410563
                      (.unit true 21 6377859
                      (.contra false 8700162))))
                      (.unit true 19 6652289
                      (.unit true 11 5833413
                      (.unit false 7 3453186
                      (.unit true 21 7426951
                      (.contra false 6115970))))))))))))
                  (.branch 11
                    (.branch 20
                      (.unit false 9 8741570
                      (.unit false 12 8479490
                      (.branch 18
                        (.unit false 14 8995458
                        (.unit false 7 8209218
                        (.unit true 21 7426951
                        (.contra false 8209026))))
                        (.unit true 6 6365958
                        (.unit true 3 7939011
                        (.unit false 14 7422854
                        (.unit false 5 2654530
                        (.unit true 19 7418757
                        (.unit false 7 9228675
                        (.unit true 21 7426951
                        (.contra false 6115970)))))))))))
                      (.branch 19
                        (.unit false 21 6115970
                        (.unit true 5 5853505
                        (.unit false 3 10264898
                        (.unit false 18 6103685
                        (.contra true 5853441)))))
                        (.unit true 3 6111489
                        (.unit false 5 10264898
                        (.unit true 18 6385985
                        (.unit true 21 5853505
                        (.contra false 6378179)))))))
                    (.unit true 12 7144193
                    (.unit false 20 8479490
                    (.unit true 7 6877892
                    (.unit true 5 8209348
                    (.unit false 3 2650434
                    (.unit true 14 7410563
                    (.contra false 3719618)))))))))
                (.unit true 9 8754184
                (.branch 7
                  (.branch 4
                    (.unit false 11 3453186
                    (.branch 14
                      (.unit false 18 7414660
                      (.unit false 5 9736450
                      (.unit false 19 8483652
                      (.unit true 6 6652289
                      (.unit false 3 3449219
                      (.contra true 5026307))))))
                      (.unit true 3 7410563
                      (.unit true 12 7451393
                      (.unit false 20 8479490
                      (.unit false 6 3182979
                      (.contra true 7422854)))))))
                    (.unit true 12 4243972
                    (.unit false 20 8479490
                    (.unit true 19 7172612
                    (.branch 5
                      (.unit false 14 7418757
                      (.unit true 6 7422854
                      (.unit false 18 6365958
                      (.contra true 6906372))))
                      (.unit true 11 8209348
                      (.unit true 21 5853505
                      (.contra false 6116034))))))))
                  (.unit true 14 4256257
                  (.unit true 19 9241089
                  (.unit false 5 7418757
                  (.unit true 18 6918657
                  (.unit false 4 7414660
                  (.unit true 12 4243972
                  (.unit false 20 8479490
                  (.unit true 3 2117889
                  (.unit false 21 6378243
                  (.contra true 5853505)))))))))))))
              (.unit true 14 4522113
              (.unit true 18 4788353
              (.unit false 4 7414660
              (.unit true 3 1060993
              (.branch 8
                (.unit false 5 9753091
                (.branch 20
                  (.unit false 6 7422854
                  (.unit true 7 1859713
                  (.unit false 21 7426951
                  (.contra true 7102593))))
                  (.unit true 7 7168450
                  (.unit false 21 7426951
                  (.contra true 5853505)))))
                (.unit true 6 2121986
                (.unit false 12 6365958
                (.contra true 4243972)))))))))
            (.unit true 2 7147649
            (.unit true 9 7185025
            (.unit true 11 7185089
            (.unit false 20 8741570
            (.unit true 5 5304965
            (.unit true 6 8479750
            (.branch 7
              (.unit false 4 2920706
              (.unit false 18 7676613
              (.unit true 14 7414660
              (.unit false 19 7418757
              (.unit true 8 7172612
              (.unit true 3 6111489
              (.contra false 10256706)))))))
              (.unit true 3 9257603
              (.unit false 8 10256706
              (.contra true 8479687)))))))))))))
      (.unit true 14 7402369
      (.branch 7
        (.unit false 21 7426951
        (.branch 2
          (.branch 12
            (.unit false 16 7406466
            (.branch 5
              (.unit false 9 3707330
              (.unit false 10 3719618
              (.unit true 3 7668547
              (.unit true 17 7185025
              (.unit false 11 7410563
              (.unit true 20 5853889
              (.unit false 19 6644034
              (.unit false 8 10314050
              (.unit true 4 7172612
              (.unit false 18 6381826
              (.contra true 8487944)))))))))))
              (.unit true 8 6902597
              (.branch 10
                (.unit false 20 8479490
                (.unit false 4 3719426
                (.unit true 11 8209348
                (.unit true 17 5853505
                (.unit false 3 7410563
                (.unit true 19 6111489
                (.unit false 6 6631938
                (.contra true 5853569))))))))
                (.unit true 20 5304965
                (.unit false 6 7422854
                (.unit true 11 6902405
                (.unit false 9 8741570
                (.contra true 8761729)))))))))
            (.branch 18
              (.branch 4
                (.unit false 20 6381826
                (.unit false 10 7414660
                (.unit true 5 5304965
                (.unit true 11 5853889
                (.unit false 9 2920706
                (.unit true 6 7164678
                (.unit false 8 2121986
                (.contra true 5853761))))))))
                (.branch 16
                  (.unit false 9 4784706
                  (.unit true 6 7164678
                  (.branch 8
                    (.unit false 20 7422854
                    (.unit false 10 8487944
                    (.unit true 5 5304965
                    (.unit true 11 5853889
                    (.unit true 19 8733313
                    (.contra false 6889922))))))
                    (.unit true 19 7172612
                    (.unit true 17 6640132
                    (.unit true 5 9998657
                    (.unit true 20 5853761
                    (.contra false 6914498))))))))
                  (.unit true 11 7144193
                  (.unit true 17 7934785
                  (.unit false 3 7410563
                  (.unit true 10 7668547
                  (.contra false 8225671)))))))
              (.unit true 6 6365958
              (.unit true 3 7939011
              (.branch 17
                (.unit false 11 7410563
                (.unit true 19 6345473
                (.unit false 20 6644930
                (.unit true 10 5853889
                (.unit false 4 10002819
                (.unit true 16 7144193
                (.unit false 9 9241154
                (.contra true 8741700))))))))
                (.unit true 11 6607617
                (.unit true 5 7938881
                (.unit false 8 10256706
                (.unit true 4 6640132
                (.unit false 9 2388226
                (.contra true 7938625)))))))))))
          (.branch 4
            (.branch 18
              (.unit false 10 7414660
              (.branch 11
                (.unit false 3 10019267
                (.unit true 16 7668547
                (.unit false 20 5841604
                (.unit true 12 8479490
                (.unit true 19 5853313
                (.contra false 7959236))))))
                (.unit true 20 5853889
                (.unit true 12 3457153
                (.unit false 6 6365958
                (.branch 16
                  (.unit false 8 4243972
                  (.unit false 19 7959556
                  (.contra true 6115842)))
                  (.unit true 3 7668547
                  (.unit true 5 6902405
                  (.unit true 17 7147649
                  (.unit false 8 6636035
                  (.unit true 9 2924673
                  (.unit false 19 7418757
                  (.contra true 6115842)))))))))))))
              (.branch 16
                (.branch 12
                  (.unit false 8 4243972
                  (.unit false 19 7959556
                  (.unit true 20 5853313
                  (.unit false 10 7971716
                  (.unit true 17 7180930
                  (.unit true 5 6103685
                  (.unit true 6 6115842
                  (.unit false 11 5833413
                  (.contra true 6115970)))))))))
                  (.unit true 6 6365958
                  (.unit true 3 7939011
                  (.unit true 11 8179841
                  (.unit false 17 7410563
                  (.unit true 10 7713538
                  (.contra false 10002819)))))))
                (.unit true 17 4788353
                (.unit true 11 6878018
                (.unit false 3 7410563
                (.unit true 12 7939011
                (.unit true 6 6377859
                (.unit true 19 5046465
                (.unit false 8 9007812
                (.unit true 5 6902597
                (.contra false 9507525)))))))))))
            (.unit true 3 1060993
            (.branch 17
              (.unit false 11 7410563
              (.unit true 9 3985666
              (.unit true 16 8188162
              (.unit false 8 8754184
              (.unit true 6 2121986
              (.unit false 12 3182979
              (.unit true 19 7172612
              (.unit true 10 3457153
              (.contra false 6894211)))))))))
              (.unit true 19 6115586
              (.unit true 8 6640132
              (.unit true 11 4518146
              (.unit true 12 7672066
              (.unit false 20 5825219
              (.unit true 18 6381826
              (.unit false 5 6370053
              (.unit true 10 5304965
              (.unit false 16 8487944
              (.contra true 5853505)))))))))))))))
        (.branch 2
          (.branch 12
            (.unit false 16 7406466
            (.branch 10
              (.unit false 20 8479490
              (.branch 4
                (.unit false 8 3719426
                (.unit true 9 4231681
                (.unit true 19 9241089
                (.unit false 5 7418757
                (.unit true 21 6902597
                (.contra false 6086914))))))
                (.unit true 11 6877892
                (.unit true 9 8733508
                (.branch 19
                  (.unit false 5 7418757
                  (.unit false 21 6116034
                  (.unit true 8 6902597
                  (.unit true 17 5853505
                  (.contra false 8729218)))))
                  (.unit true 3 6111489
                  (.unit false 6 3182979
                  (.contra true 6894406))))))))
              (.unit true 3 7668547
              (.branch 9
                (.unit false 6 3182979
                (.unit true 20 8479750
                (.unit false 11 8741570
                (.unit true 5 9744769
                (.unit false 19 7418757
                (.contra true 7680838))))))
                (.unit true 8 4231681
                (.unit true 17 6886017
                (.unit false 11 7410563
                (.unit true 5 7144129
                (.unit false 20 10314050
                (.unit true 6 8479750
                (.unit false 18 6365958
                (.unit false 4 2121986
                (.contra true 5829316)))))))))))))
            (.branch 6
              (.branch 8
                (.unit false 4 2121986
                (.unit false 20 7422854
                (.branch 16
                  (.unit false 10 4235778
                  (.unit true 5 5304965
                  (.branch 3
                    (.unit false 11 10256706
                    (.unit true 21 5853889
                    (.unit true 19 6079169
                    (.unit true 18 5829316
                    (.contra false 6115650)))))
                    (.unit true 17 5296771
                    (.unit false 9 8754184
                    (.contra true 8704257))))))
                  (.unit true 11 7144193
                  (.unit true 17 7934785
                  (.unit false 3 7410563
                  (.unit true 19 6111489
                  (.contra false 6631938))))))))
                (.branch 16
                  (.branch 20
                    (.unit false 10 8479750
                    (.unit false 4 7430530
                    (.unit true 19 7172612
                    (.branch 3
                      (.unit false 17 6644930
                      (.unit true 21 6640132
                      (.unit true 18 6627841
                      (.contra false 6378626))))
                      (.unit true 5 2117889
                      (.unit false 9 7418757
                      (.contra true 9048321)))))))
                    (.unit true 5 7160581
                    (.unit true 19 7955399
                    (.unit false 9 7418757
                    (.unit true 21 5853761
                    (.branch 3
                      (.unit false 18 6115650
                      (.unit false 11 5570882
                      (.unit true 17 6607617
                      (.contra false 5583170))))
                      (.unit true 18 7939011
                      (.unit false 4 6103298
                      (.unit true 11 10256641
                      (.unit false 10 6902405
                      (.contra true 8704257)))))))))))
                  (.unit true 4 4243972
                  (.unit true 9 4231681
                  (.unit true 19 9241089
                  (.unit false 5 7418757
                  (.unit true 21 6902597
                  (.unit false 17 6115586
                  (.unit true 18 6918657
                  (.unit false 20 6381826
                  (.contra true 7160581)))))))))))
              (.unit true 18 6365958
              (.unit true 5 3436929
              (.unit true 19 9490881
              (.unit false 9 7418757
              (.unit true 3 3182979
              (.unit true 21 7164678
              (.unit false 16 6115650
              (.unit true 8 4231681
              (.unit true 20 9265990
              (.unit false 4 6381826
              (.unit true 11 7144193
              (.contra false 5825219))))))))))))))
          (.branch 20
            (.branch 8
              (.unit false 6 7422854
              (.branch 12
                (.branch 4
                  (.unit false 16 4243972
                  (.branch 18
                    (.unit false 10 7414660
                    (.unit true 3 7668547
                    (.unit true 17 7147649
                    (.unit false 11 7410563
                    (.unit true 5 9744769
                    (.contra false 6636035))))))
                    (.unit true 9 8750022
                    (.unit true 17 4788353
                    (.unit true 11 6878018
                    (.unit false 3 7410563
                    (.unit true 10 7668547
                    (.unit true 21 6377859
                    (.contra false 8475396)))))))))
                  (.unit true 3 1060993
                  (.unit true 5 1859713
                  (.unit false 17 6636035
                  (.unit true 11 4518146
                  (.unit true 19 5050626
                  (.contra false 5825219)))))))
                (.unit true 18 6365958
                (.unit true 5 9728129
                (.unit true 19 9490881
                (.unit false 9 7418757
                (.unit true 3 3182979
                (.unit false 17 7442947
                (.unit true 4 7672066
                (.unit false 10 7414660
                (.contra true 7713538)))))))))))
              (.branch 6
                (.branch 16
                  (.unit false 10 8479750
                  (.unit true 9 2658433
                  (.unit true 17 7148162
                  (.branch 3
                    (.unit false 12 3182979
                    (.unit false 11 7410563
                    (.contra true 3457153)))
                    (.unit true 5 2650434
                    (.unit false 11 5833413
                    (.contra true 9306305)))))))
                  (.unit true 9 9212033
                  (.unit true 19 9241089
                  (.unit false 5 7418757
                  (.unit true 3 4227265
                  (.unit false 12 3182979
                  (.unit true 4 4243972
                  (.unit false 17 6111619
                  (.unit true 18 4788353
                  (.unit false 10 7414660
                  (.contra true 7147649)))))))))))
                (.unit true 4 2121986
                (.unit true 5 2125953
                (.unit true 9 2392193
                (.unit false 19 7418757
                (.unit true 12 9490881
                (.unit true 16 9241089
                (.unit true 17 7180802
                (.unit true 21 6115842
                (.contra false 6640196)))))))))))
            (.unit true 5 7692738
            (.unit true 9 7692866
            (.unit false 19 7418757
            (.unit true 21 5853313
            (.branch 12
              (.branch 3
                (.unit false 18 6378243
                (.unit true 17 5320833
                (.unit false 11 7410563
                (.contra true 8209218))))
                (.unit true 4 1060993
                (.unit true 10 6083203
                (.unit false 18 7414660
                (.unit true 11 8209218
                (.unit false 16 6902405
                (.contra true 5046465)))))))
              (.unit true 10 8479490
              (.unit true 6 9490881
              (.unit true 8 7955399
              (.unit true 3 7958721
              (.unit false 11 3715459
              (.unit true 18 8179841
              (.unit false 4 7414660
              (.unit false 16 8487944
              (.contra true 7144193))))))))))))))))))))

theorem checkChordCertTree_fortyTwo_ok :
    checkChordCertTree 42 [(1, true)] circulantFortyTwoCertTree = true := by
  decide +kernel

/-- **Complete $N = 42$ Circulant Exhaustion**: no circulant graph on $42$ vertices is
$(5, 5)$-Ramsey-free (proving that Exoo's $42$-vertex lower bound cannot be achieved by any
circulant graph). -/
theorem no_ramseyFree_circulantByPred_fortyTwo :
    ∀ p : ℕ → Bool, ¬ IsRamseyFree (circulantByPred 42 p) 5 5 :=
  no_ramseyFree_circulantByPred_of_tree 42 circulantFortyTwoCertTree
    checkChordCertTree_fortyTwo_ok

theorem no_ramseyFree_circulantGraph_fortyTwo :
    ∀ chords : List ℕ, ¬ IsRamseyFree (circulantGraph 42 chords) 5 5 := by
  intro chords
  rw [circulantGraph_eq_circulantByPred]
  exact no_ramseyFree_circulantByPred_fortyTwo (fun d => chords.contains d)

/-- Height-$21$, $3{,}140$-node ($434$-split, $435$-leaf) refutation tree for all $2^{21}$
circulants on $N = 43$ vertices. -/
def circulantFortyThreeCertTree : ChordCertTree :=
  (.branch 2
    (.branch 4
      (.branch 6
        (.unit false 8 2121986
        (.branch 9
          (.branch 13
            (.unit false 17 7934788
            (.branch 11
              (.unit false 7 3453186
              (.unit false 15 3985666
              (.unit false 21 8966402
              (.unit true 14 7426951
              (.branch 18
                (.unit false 16 7676162
                (.unit true 20 9503233
                (.contra false 8995522)))
                (.unit true 10 6889985
                (.unit true 19 6918657
                (.unit false 5 7701125
                (.unit false 20 6349444
                (.unit true 16 9503233
                (.unit false 3 7668546
                (.contra true 7434755))))))))))))
              (.branch 15
                (.unit false 19 7418692
                (.unit true 16 8487944
                (.branch 12
                  (.unit false 10 10273154
                  (.unit true 21 8741569
                  (.contra false 7164678)))
                  (.unit true 20 8471297
                  (.unit false 14 7664002
                  (.branch 7
                    (.unit false 3 7958979
                    (.unit true 21 5825219
                    (.contra false 9028422)))
                    (.unit true 5 9536261
                    (.unit false 10 5304965
                    (.contra true 8225671)))))))))
                (.branch 16
                  (.branch 7
                    (.unit false 18 9016327
                    (.unit false 3 9474434
                    (.unit true 14 7410563
                    (.unit false 5 9998594
                    (.unit false 20 9503298
                    (.contra true 7434755))))))
                    (.branch 18
                      (.branch 12
                        (.unit false 14 4784386
                        (.unit true 21 7426951
                        (.contra false 9003844)))
                        (.branch 20
                          (.unit false 14 5316866
                          (.unit true 21 7426951
                          (.contra false 5849346)))
                          (.unit true 19 8471297
                          (.unit true 3 8221379
                          (.unit false 10 5046659
                          (.unit true 21 8741569
                          (.contra false 5845379)))))))
                      (.unit true 14 8491911
                      (.unit true 10 6889985
                      (.unit true 19 6918657
                      (.unit false 5 7701125
                      (.unit false 3 5046659
                      (.unit true 20 7434755
                      (.contra false 5300868)))))))))
                  (.unit true 19 8487944
                  (.unit true 10 7451329
                  (.unit true 12 7451393
                  (.unit false 3 3182979
                  (.unit false 18 6365958
                  (.unit false 14 8708354
                  (.contra true 7410563)))))))))))
            (.branch 12
              (.unit false 3 3182979
              (.branch 16
                (.unit false 10 10273154
                (.unit true 20 8745795
                (.branch 18
                  (.unit false 7 9016327
                  (.unit false 14 4784386
                  (.unit true 21 7954945
                  (.contra false 5849346))))
                  (.unit true 5 10015235
                  (.branch 7
                    (.unit false 19 9536261
                    (.unit false 11 2920706
                    (.unit false 14 9998594
                    (.contra true 6611649))))
                    (.unit true 17 6889985
                    (.unit true 15 7393923
                    (.unit false 14 8192258
                    (.unit true 11 8491911
                    (.contra false 7410370))))))))))
                (.branch 5
                  (.branch 14
                    (.unit false 7 9998594
                    (.branch 19
                      (.unit false 10 7701125
                      (.unit false 18 6365958
                      (.unit true 17 6889985
                      (.contra false 8205186))))
                      (.unit true 11 8487944
                      (.branch 20
                        (.unit false 18 8995522
                        (.unit true 17 6918657
                        (.contra false 9769669)))
                        (.unit true 10 8745795
                        (.unit true 15 9503233
                        (.contra false 10269058)))))))
                    (.unit true 17 7934849
                    (.unit true 21 7955329
                    (.contra false 6902340))))
                  (.unit true 11 4239875
                  (.unit true 10 4248067
                  (.unit true 21 10027523
                  (.unit false 20 9003714
                  (.unit true 15 10056195
                  (.contra false 8962434)))))))))
              (.branch 15
                (.branch 17
                  (.unit false 19 7418114
                  (.unit false 11 7410370
                  (.unit true 16 8487944
                  (.unit true 20 6345473
                  (.unit true 18 6607617
                  (.unit false 7 9016327
                  (.unit true 5 9536261
                  (.unit false 10 5304965
                  (.unit true 21 8741569
                  (.contra false 5849346))))))))))
                  (.branch 18
                    (.branch 14
                      (.branch 20
                        (.unit false 16 5316866
                        (.unit false 11 8995522
                        (.unit true 19 8487944
                        (.unit false 21 6381826
                        (.unit true 10 8741569
                        (.contra false 6349444))))))
                        (.branch 11
                          (.unit false 3 8463235
                          (.unit true 10 8745795
                          (.contra false 7676804)))
                          (.unit true 19 6345473
                          (.unit false 3 9773635
                          (.unit true 10 8745795
                          (.contra false 7414660))))))
                      (.unit true 16 7136065
                      (.unit false 7 9016327
                      (.unit true 21 7954945
                      (.unit false 20 5849346
                      (.unit false 19 7164290
                      (.unit true 5 9536261
                      (.unit false 11 8475653
                      (.contra true 6345473)))))))))
                    (.unit true 14 6873921
                    (.unit true 5 8201025
                    (.unit true 19 6918977
                    (.unit false 10 7701125
                    (.unit true 7 6889985
                    (.contra false 9998594))))))))
                (.unit true 14 7664513
                (.branch 20
                  (.branch 16
                    (.unit false 18 5316866
                    (.unit false 7 9503298
                    (.unit false 10 5300868
                    (.unit true 17 6889985
                    (.unit false 3 6910339
                    (.contra true 7393923))))))
                    (.unit true 11 7394049
                    (.unit true 3 7406401
                    (.contra false 8483395))))
                  (.branch 7
                    (.unit false 5 9998594
                    (.unit true 10 5304965
                    (.unit false 3 10264963
                    (.contra true 8221187))))
                    (.unit true 16 9503233
                    (.unit true 5 7422789
                    (.unit true 21 7955399
                    (.unit false 11 8475653
                    (.unit true 19 6345473
                    (.unit false 10 7701125
                    (.unit true 3 8745795
                    (.contra false 6377794))))))))))))))
          (.branch 17
            (.branch 13
              (.unit false 15 7934914
              (.branch 19
                (.unit false 11 8467266
                (.branch 20
                  (.unit false 21 6115586
                  (.unit true 10 8741569
                  (.contra false 10301826)))
                  (.branch 12
                    (.unit false 18 6365958
                    (.unit false 7 9515782
                    (.unit true 14 8491911
                    (.unit true 16 9016327
                    (.unit false 10 4251906
                    (.contra true 9278407))))))
                    (.unit true 21 8475393
                    (.unit false 5 6902018
                    (.unit true 10 5304965
                    (.unit true 3 8221187
                    (.unit false 7 3449219
                    (.unit true 16 4231681
                    (.contra false 5046659))))))))))
                (.branch 10
                  (.branch 16
                    (.unit false 12 10273154
                    (.unit false 3 8716675
                    (.unit true 21 6353667
                    (.unit false 20 9781892
                    (.unit true 11 8471297
                    (.contra false 8479750))))))
                    (.unit true 11 8487944
                    (.unit true 7 4231681
                    (.contra false 10277250))))
                  (.unit true 18 5022273
                  (.branch 20
                    (.branch 16
                      (.unit false 14 5316866
                      (.unit false 21 5849346
                      (.unit true 7 7426951
                      (.contra false 7160066))))
                      (.unit true 11 8487944
                      (.unit true 7 4231681
                      (.unit false 14 8491911
                      (.unit true 5 7701125
                      (.contra false 6635970))))))
                    (.unit true 11 5288577
                    (.unit true 14 8995457
                    (.unit false 7 8491911
                    (.unit true 16 4231681
                    (.contra false 7676162))))))))))
              (.branch 21
                (.branch 15
                  (.unit false 19 5583106
                  (.unit false 11 8475588
                  (.unit true 16 8487944
                  (.unit false 20 7430530
                  (.unit true 10 5288577
                  (.unit true 12 6345473
                  (.contra false 10273154)))))))
                  (.unit true 14 7664513
                  (.branch 20
                    (.unit false 3 6910339
                    (.unit false 19 6115586
                    (.unit false 16 7696770
                    (.unit true 11 8487944
                    (.unit true 7 4231681
                    (.unit false 18 8491911
                    (.contra true 7443009)))))))
                    (.branch 10
                      (.branch 12
                        (.unit false 16 4251906
                        (.unit true 7 4231681
                        (.unit false 19 8708354
                        (.unit true 11 8487944
                        (.contra false 5563012)))))
                        (.branch 3
                          (.unit false 7 10264963
                          (.unit true 16 4231681
                          (.unit true 5 7422789
                          (.unit false 19 7701125
                          (.unit false 11 8475653
                          (.contra true 6345473))))))
                          (.unit true 16 7406401
                          (.unit true 5 8221187
                          (.unit false 19 7701125
                          (.unit false 11 8475653
                          (.contra true 6345473)))))))
                      (.unit true 5 5304965
                      (.unit false 19 6902018
                      (.unit true 18 5022273
                      (.unit true 11 5288577
                      (.unit false 16 8475653
                      (.unit false 7 8491911
                      (.contra true 4231681)))))))))))
                (.unit true 14 7955009
                (.unit true 12 8217153
                (.branch 10
                  (.unit false 16 4251906
                  (.unit false 19 8708354
                  (.unit true 11 8487944
                  (.branch 7
                    (.unit false 5 3719618
                    (.unit false 3 10264963
                    (.contra true 10027523)))
                    (.unit true 18 9016327
                    (.unit true 15 4231681
                    (.contra false 7676804)))))))
                  (.unit true 11 8741569
                  (.unit false 20 7697158
                  (.unit true 3 8745795
                  (.unit false 15 8196994
                  (.unit true 5 5304965
                  (.unit false 19 8205186
                  (.unit true 18 5022273
                  (.unit false 7 8491911
                  (.contra true 7955399))))))))))))))
            (.unit true 18 9016392
            (.branch 16
              (.branch 14
                (.unit false 12 4784386
                (.unit false 20 5316866
                (.unit false 11 7676162
                (.unit true 19 8471297
                (.unit true 21 8475393
                (.unit false 3 6644099
                (.contra true 9007811)))))))
                (.branch 21
                  (.unit false 20 5849346
                  (.branch 19
                    (.unit false 12 6365958
                    (.unit false 3 6644099
                    (.contra true 7709443)))
                    (.unit true 10 8995457
                    (.unit false 12 10273154
                    (.unit true 11 8471297
                    (.unit false 5 8475653
                    (.contra true 8205189)))))))
                  (.branch 12
                    (.unit false 19 6365958
                    (.unit false 10 10273154
                    (.unit true 20 8995457
                    (.unit false 7 7160066
                    (.contra true 8749959)))))
                    (.unit true 5 8233861
                    (.unit true 20 9261633
                    (.unit false 7 7160066
                    (.unit true 15 7426951
                    (.unit false 10 5304965
                    (.contra true 9003521)))))))))
              (.unit true 7 4493825
              (.branch 21
                (.branch 3
                  (.unit false 20 6643970
                  (.unit false 15 7426435
                  (.unit false 14 6640067
                  (.unit true 13 7664513
                  (.unit false 10 3449219
                  (.unit true 5 5304965
                  (.unit true 11 7123585
                  (.contra false 10015106))))))))
                  (.branch 11
                    (.unit false 14 8491911
                    (.unit true 13 7934849
                    (.unit false 15 5829316
                    (.unit true 12 7664387
                    (.unit false 19 6365958
                    (.unit false 5 7938821
                    (.unit true 10 7701125
                    (.unit false 20 8741634
                    (.contra true 7418757)))))))))
                    (.unit true 19 8487944
                    (.unit false 12 6365958
                    (.unit true 10 7123585
                    (.unit true 15 7451393
                    (.contra false 10310018)))))))
                (.unit true 13 9265729
                (.branch 5
                  (.unit false 20 6635970
                  (.unit false 12 7938821
                  (.unit true 11 8475393
                  (.contra false 10015106))))
                  (.unit true 11 8475653
                  (.unit false 14 8491911
                  (.unit true 10 7169089
                  (.unit false 3 3449219
                  (.unit true 19 7176707
                  (.unit false 12 6365958
                  (.contra true 7672579))))))))))))))))
        (.branch 12
          (.branch 8
            (.unit false 16 4243972
            (.branch 10
              (.unit false 14 3719426
              (.unit false 20 9224450
              (.branch 7
                (.branch 5
                  (.unit false 3 10514690
                  (.unit true 17 6910339
                  (.contra false 10011074)))
                  (.branch 15
                    (.branch 11
                      (.unit false 3 10269123
                      (.unit true 17 6910339
                      (.unit false 13 7934914
                      (.unit false 19 5042692
                      (.unit true 18 6631809
                      (.contra false 8754119))))))
                      (.unit true 21 8475653
                      (.branch 3
                        (.unit false 18 7442883
                        (.unit true 19 6652289
                        (.contra false 5808579)))
                        (.unit true 17 6910339
                        (.unit false 13 7934914
                        (.unit false 19 5583106
                        (.contra true 7942531)))))))
                    (.unit true 13 7664513
                    (.unit true 21 7430529
                    (.unit true 9 8995717
                    (.unit false 17 7934788
                    (.unit true 3 6910339
                    (.unit false 19 8737538
                    (.unit true 18 6652289
                    (.contra false 8999683))))))))))
                (.unit true 13 9757121
                (.branch 21
                  (.branch 9
                    (.unit false 17 7934788
                    (.unit true 3 6910339
                    (.unit false 11 8966402
                    (.unit true 18 8491911
                    (.contra false 8999683)))))
                    (.unit true 18 9016327
                    (.unit false 17 6640132
                    (.unit true 3 6910339
                    (.contra false 6640451)))))
                  (.unit true 15 7426951
                  (.unit false 17 7934914
                  (.contra true 7164353))))))))
              (.branch 11
                (.branch 7
                  (.branch 9
                    (.unit false 5 2920706
                    (.unit false 13 3453186
                    (.unit false 18 9482498
                    (.unit true 19 6631809
                    (.unit false 15 5042692
                    (.unit true 20 5304965
                    (.contra false 9270020)))))))
                    (.branch 15
                      (.unit false 3 10269123
                      (.unit false 19 5042692
                      (.unit true 13 5046659
                      (.unit false 17 7934914
                      (.unit true 20 6910339
                      (.unit true 18 7185025
                      (.unit false 14 8491911
                      (.unit true 5 7701125
                      (.contra false 6635970)))))))))
                      (.branch 19
                        (.unit false 5 9536261
                        (.unit true 20 5304965
                        (.contra false 9270020)))
                        (.unit true 18 8991361
                        (.unit false 14 8491911
                        (.unit true 13 7664513
                        (.unit true 5 7701125
                        (.unit true 20 8995457
                        (.contra false 6635970)))))))))
                  (.branch 17
                    (.branch 15
                      (.unit false 13 7934914
                      (.unit true 3 4247939
                      (.unit false 14 8196994
                      (.unit true 20 9757121
                      (.contra false 8221379)))))
                      (.unit true 21 7430593
                      (.branch 9
                        (.unit false 13 7934788
                        (.unit true 14 7664513
                        (.unit false 20 9003714
                        (.unit true 3 8745795
                        (.unit true 5 5304965
                        (.contra false 7672579))))))
                        (.unit true 18 9016327
                        (.unit false 13 6640132
                        (.unit true 14 7664513
                        (.contra false 6906372)))))))
                    (.unit true 9 7148161
                    (.unit true 20 8745990
                    (.unit false 21 9003714
                    (.unit true 5 7168385
                    (.unit true 15 7430593
                    (.unit false 13 3985666
                    (.unit true 3 4247939
                    (.contra false 8221187))))))))))
                (.unit true 21 8741569
                (.unit true 5 10006913
                (.unit true 17 7148225
                (.unit false 19 6902018
                (.unit false 9 6902340
                (.unit true 20 5288577
                (.branch 18
                  (.unit false 3 6643970
                  (.unit true 13 5046659
                  (.contra false 6640132)))
                  (.unit true 15 8991361
                  (.unit false 13 7934914
                  (.unit true 3 5046659
                  (.contra false 8221187))))))))))))))
            (.branch 14
              (.branch 16
                (.unit false 10 4251906
                (.unit false 18 4784386
                (.unit false 15 8192258
                (.branch 7
                  (.branch 9
                    (.unit false 5 9998594
                    (.unit true 20 5304965
                    (.contra false 9503298)))
                    (.unit true 17 9016392
                    (.unit true 19 5022273
                    (.unit false 5 9536261
                    (.unit true 20 5304965
                    (.unit false 21 6115586
                    (.unit true 11 8741569
                    (.contra false 8237764))))))))
                  (.unit true 17 6889985
                  (.unit true 3 7414403
                  (.unit true 20 9278407
                  (.unit false 9 7709443
                  (.unit true 19 5022273
                  (.unit false 21 6115586
                  (.unit true 11 8741569
                  (.unit true 13 9789889
                  (.contra false 7668546)))))))))))))
                (.branch 19
                  (.unit false 10 8708354
                  (.branch 17
                    (.unit false 5 8205186
                    (.unit false 15 7447426
                    (.unit true 20 5304965
                    (.unit true 21 7430529
                    (.contra false 6115586)))))
                    (.unit true 11 7148225
                    (.branch 7
                      (.unit false 5 9536261
                      (.unit false 18 8491911
                      (.unit true 9 9016392
                      (.unit true 21 7168385
                      (.unit false 15 7426951
                      (.unit true 20 5304965
                      (.contra false 9003714)))))))
                      (.unit true 9 4493825
                      (.unit true 18 6889985
                      (.unit false 20 8995522
                      (.contra true 8745990))))))))
                  (.unit true 11 8487944
                  (.branch 7
                    (.unit false 18 8491911
                    (.branch 9
                      (.unit false 5 2920706
                      (.unit true 13 6631809
                      (.contra false 3453186)))
                      (.unit true 17 9016392
                      (.unit true 10 5022273
                      (.unit false 5 3719618
                      (.unit true 13 6631809
                      (.unit false 15 7934914
                      (.unit true 21 7430529
                      (.contra false 8737476)))))))))
                    (.branch 18
                      (.branch 15
                        (.unit false 3 8463235
                        (.unit false 10 7676804
                        (.unit true 13 4247939
                        (.unit false 17 7934914
                        (.unit true 9 4493825
                        (.contra false 3985666))))))
                        (.unit true 21 7430593
                        (.unit true 9 4231681
                        (.unit true 20 9503233
                        (.contra false 5849794)))))
                      (.unit true 9 9016327
                      (.unit true 5 6582657
                      (.unit true 17 6918593
                      (.unit false 3 7672579
                      (.unit true 21 6644929
                      (.contra false 6902340)))))))))))
              (.branch 7
                (.branch 5
                  (.unit false 19 9536261
                  (.branch 3
                    (.unit false 9 2388226
                    (.unit false 10 10514690
                    (.unit true 18 5022273
                    (.unit true 20 8995457
                    (.contra false 6582594)))))
                    (.branch 11
                      (.unit false 9 2920706
                      (.branch 20
                        (.unit false 16 8237764
                        (.branch 18
                          (.unit false 13 6635970
                          (.unit true 15 7664513
                          (.unit false 10 5304965
                          (.contra true 5046659))))
                          (.unit true 17 9016392
                          (.unit true 10 5022273
                          (.contra false 10011074)))))
                        (.unit true 17 6910339
                        (.unit true 10 8995457
                        (.contra false 10011074)))))
                      (.unit true 16 8487944
                      (.unit true 17 4514179
                      (.unit false 10 10011074
                      (.unit true 21 8741569
                      (.unit false 9 6902340
                      (.unit true 18 5022273
                      (.unit true 20 5288577
                      (.contra false 5849346)))))))))))
                  (.branch 13
                    (.branch 11
                      (.unit false 9 3453186
                      (.branch 15
                        (.unit false 17 7934914
                        (.unit true 18 9016392
                        (.unit false 21 5829316
                        (.unit true 16 7168385
                        (.unit false 20 7160066
                        (.unit true 3 6910339
                        (.contra false 7939011)))))))
                        (.unit true 20 8995717
                        (.unit false 16 8237764
                        (.unit true 21 7430529
                        (.unit false 10 8741634
                        (.contra true 4256129)))))))
                      (.unit true 3 3715459
                      (.branch 16
                        (.unit false 20 7958979
                        (.branch 15
                          (.unit false 17 7934914
                          (.unit false 18 7939011
                          (.unit true 9 9016392
                          (.unit true 19 6652289
                          (.contra false 7140099)))))
                          (.unit true 10 5304965
                          (.unit true 9 8995717
                          (.unit false 18 9016327
                          (.unit true 19 6652289
                          (.contra false 9486914)))))))
                        (.unit true 21 8475653
                        (.unit true 19 8487944
                        (.unit true 10 10006913
                        (.unit false 20 8745795
                        (.unit false 9 8737538
                        (.unit true 15 8995717
                        (.contra false 5808579))))))))))
                    (.unit true 15 7664513
                    (.branch 19
                      (.branch 21
                        (.unit false 17 5583106
                        (.branch 3
                          (.unit false 18 7442883
                          (.unit true 9 9016392
                          (.contra false 6353667)))
                          (.unit true 20 6910339
                          (.unit true 16 7934849
                          (.unit false 18 5849346
                          (.unit true 9 9016392
                          (.contra false 9523778)))))))
                        (.unit true 9 7955009
                        (.unit true 16 7955329
                        (.unit false 18 9016327
                        (.unit false 17 7418114
                        (.contra true 6890309))))))
                      (.unit true 18 6631809
                      (.unit true 11 9274053
                      (.unit false 9 9482498
                      (.contra true 9298305))))))))
                (.unit true 13 3703233
                (.unit true 15 3965377
                (.unit false 17 7934914
                (.branch 18
                  (.branch 3
                    (.unit false 10 8241987
                    (.unit false 16 7939011
                    (.unit true 9 4493825
                    (.unit true 11 7148225
                    (.contra false 3985666)))))
                    (.unit true 20 6910339
                    (.unit true 11 4514179
                    (.unit false 9 3985666
                    (.unit true 16 4493825
                    (.contra false 8238020))))))
                  (.unit true 11 8491911
                  (.unit true 9 9016392
                  (.contra false 3985666))))))))))
          (.branch 19
            (.branch 5
              (.branch 21
                (.unit false 17 6902018
                (.branch 20
                  (.unit false 18 6381826
                  (.branch 15
                    (.unit false 8 7434756
                    (.unit true 9 9016392
                    (.contra false 7438916)))
                    (.branch 11
                      (.unit false 16 8475653
                      (.branch 13
                        (.unit false 9 8966402
                        (.unit true 3 3182979
                        (.unit false 10 8745795
                        (.contra true 7185025))))
                        (.unit true 14 7664513
                        (.unit false 10 7701125
                        (.unit true 9 7185025
                        (.unit true 3 7406401
                        (.unit false 7 2388226
                        (.unit true 8 6889985
                        (.contra false 5825219)))))))))
                      (.unit true 16 7451393
                      (.unit false 3 6377794
                      (.unit true 9 3182979
                      (.unit true 14 8458627
                      (.unit false 10 7701125
                      (.unit false 7 9998594
                      (.contra true 8724929))))))))))
                  (.unit true 3 6910339
                  (.unit false 16 6377794
                  (.branch 11
                    (.branch 7
                      (.unit false 9 2388226
                      (.unit false 10 10514690
                      (.unit true 18 7185025
                      (.unit false 14 8491911
                      (.unit true 13 7136065
                      (.unit false 8 8475458
                      (.contra true 6898438)))))))
                      (.unit true 10 8745990
                      (.unit false 14 7701125
                      (.unit true 13 3723713
                      (.unit false 9 8966402
                      (.unit true 8 4493825
                      (.contra false 10527042)))))))
                    (.unit true 10 7148225
                    (.unit false 14 7701125
                    (.contra true 7697158))))))))
                (.branch 15
                  (.branch 9
                    (.unit false 17 7418114
                    (.unit false 13 7393860
                    (.unit false 10 7418436
                    (.unit true 11 8741569
                    (.unit false 7 2920706
                    (.unit false 20 7438916
                    (.contra true 9532230)))))))
                    (.unit true 3 3182979
                    (.branch 10
                      (.unit false 20 5304965
                      (.unit false 14 7701125
                      (.unit false 7 10514690
                      (.unit true 13 3723713
                      (.unit false 17 7934914
                      (.unit false 8 10527042
                      (.contra true 6898438)))))))
                      (.unit true 11 8741569
                      (.unit true 13 8217217
                      (.unit false 17 7934914
                      (.unit false 8 8466948
                      (.unit true 18 9016392
                      (.unit false 20 6635842
                      (.unit false 14 8463235
                      (.contra true 6898438)))))))))))
                  (.unit true 16 7431169
                  (.branch 7
                    (.branch 9
                      (.unit false 18 9016327
                      (.unit false 3 2388226
                      (.contra true 5579139)))
                      (.unit true 3 3182979
                      (.unit false 10 10514690
                      (.unit true 11 8741569
                      (.unit false 8 8487944
                      (.unit true 13 8217153
                      (.unit false 14 7668546
                      (.unit false 20 7172547
                      (.contra true 9257734)))))))))
                    (.unit true 14 7426951
                    (.unit false 10 7701125
                    (.unit true 11 8741569
                    (.unit false 8 8487944
                    (.unit true 13 9789889
                    (.unit false 18 7676162
                    (.unit true 17 6889985
                    (.unit false 9 7934788
                    (.unit true 3 3182979
                    (.contra false 7668546))))))))))))))
              (.branch 11
                (.branch 13
                  (.branch 9
                    (.unit false 17 7934788
                    (.unit false 7 3453186
                    (.unit false 15 3985666
                    (.unit false 21 8966402
                    (.unit true 14 7426951
                    (.unit true 16 7168385
                    (.unit false 18 7676162
                    (.unit false 3 7668546
                    (.contra true 5579139)))))))))
                    (.unit true 3 3182979
                    (.branch 15
                      (.unit false 17 7934914
                      (.unit false 8 8466948
                      (.unit true 18 9016392
                      (.unit false 14 8463235
                      (.unit true 21 8233861
                      (.unit false 20 6381826
                      (.contra true 6898438)))))))
                      (.branch 16
                        (.unit false 8 8487944
                        (.unit false 14 7668546
                        (.unit true 7 3965377
                        (.unit false 20 7172547
                        (.contra true 8995717)))))
                        (.unit true 21 7430529
                        (.unit false 8 8475458
                        (.unit true 7 4231681
                        (.unit false 17 6914882
                        (.unit true 18 9016392
                        (.unit false 14 8491911
                        (.unit false 20 6381826
                        (.contra true 8995717))))))))))))
                  (.unit true 7 3436929
                  (.branch 18
                    (.unit false 14 8491911
                    (.unit true 15 7664513
                    (.unit false 9 9482498
                    (.unit true 3 3182979
                    (.unit false 8 10269123
                    (.unit true 21 7955009
                    (.contra false 7442883)))))))
                    (.unit true 17 8201025
                    (.branch 15
                      (.unit false 21 5583106
                      (.unit true 9 8217409
                      (.contra false 7418114)))
                      (.unit true 14 7664513
                      (.unit true 3 8200579
                      (.unit false 10 3711427
                      (.unit true 20 5304965
                      (.unit false 21 6115586
                      (.unit true 16 7430529
                      (.contra false 7172547))))))))))))
                (.unit true 7 3174785
                (.unit true 10 3191169
                (.unit true 17 10011009
                (.unit false 9 6894146
                (.unit true 3 3182979
                (.unit false 14 4497859
                (.branch 20
                  (.unit false 13 8745795
                  (.unit true 15 7664513
                  (.unit false 21 5583106
                  (.unit true 16 8475653
                  (.contra false 7172547)))))
                  (.unit true 21 8475393
                  (.unit false 15 5583106
                  (.contra true 8995717))))))))))))
            (.unit true 18 6365958
            (.branch 7
              (.branch 11
                (.unit false 14 8491911
                (.unit false 9 9482498
                (.unit true 3 3182979
                (.branch 15
                  (.unit false 8 10269123
                  (.unit false 21 7442883
                  (.unit true 13 7955009
                  (.unit true 10 9003649
                  (.contra false 7393923)))))
                  (.unit true 13 7664513
                  (.branch 20
                    (.unit false 10 8745795
                    (.unit true 5 7701125
                    (.contra false 6582594)))
                    (.unit true 10 8995457
                    (.unit false 5 10514690
                    (.contra true 7418757)))))))))
                (.branch 20
                  (.unit false 16 7160066
                  (.unit true 8 8487944
                  (.branch 10
                    (.unit false 15 9257602
                    (.unit true 13 7394049
                    (.unit false 3 8745795
                    (.unit true 9 3182979
                    (.unit false 17 7934788
                    (.contra true 7451393))))))
                    (.unit true 21 8741569
                    (.unit true 17 7148225
                    (.unit false 9 9016392
                    (.unit true 3 3182979
                    (.contra false 6643970))))))))
                  (.unit true 13 6345473
                  (.unit true 8 8471297
                  (.unit true 21 6386433
                  (.unit false 17 6640132
                  (.unit true 3 6910339
                  (.unit true 5 10011009
                  (.unit false 9 2388226
                  (.contra true 8483590))))))))))
              (.unit true 5 9536261
              (.unit true 13 9753025
              (.branch 9
                (.unit false 17 7934788
                (.unit false 8 10015236
                (.unit false 14 4772420
                (.unit true 15 3965377
                (.unit false 11 3985666
                (.unit true 20 8471297
                (.unit false 10 5304965
                (.contra true 8225671))))))))
                (.unit true 3 3182979
                (.branch 10
                  (.unit false 20 8745795
                  (.unit false 8 10527042
                  (.unit true 11 8471297
                  (.unit false 15 7414595
                  (.unit true 14 3965377
                  (.unit true 16 4231681
                  (.contra false 7676162)))))))
                  (.unit true 21 9003649
                  (.unit false 20 6643970
                  (.unit true 11 5288577
                  (.unit false 16 8475653
                  (.unit true 17 7148161
                  (.unit false 15 7934914
                  (.unit true 8 4231681
                  (.contra false 6640132))))))))))))))))))
      (.branch 21
        (.branch 11
          (.branch 16
            (.unit false 5 8475653
            (.branch 19
              (.unit false 8 8487944
              (.branch 9
                (.unit false 13 6345410
                (.branch 12
                  (.unit false 20 9003714
                  (.unit false 10 8737538
                  (.unit true 3 8745795
                  (.unit true 15 5304965
                  (.contra false 6353667)))))
                  (.branch 7
                    (.unit false 18 9016327
                    (.unit true 17 8201025
                    (.unit false 10 6894146
                    (.unit false 15 7447106
                    (.unit true 14 7664513
                    (.unit true 20 5304965
                    (.contra false 9503298)))))))
                    (.unit true 3 2117889
                    (.unit true 6 3436929
                    (.unit false 18 6644099
                    (.unit true 17 8201025
                    (.unit false 20 6910339
                    (.contra true 7967493)))))))))
                (.unit true 3 2380033
                (.unit true 10 2658625
                (.unit true 13 10260801
                (.unit false 20 8745795
                (.unit false 14 7668546
                (.unit false 17 6914882
                (.unit true 18 9016392
                (.unit false 6 5046659
                (.unit true 15 8995717
                (.unit false 12 8241987
                (.contra true 6898438)))))))))))))
              (.branch 20
                (.branch 9
                  (.unit false 13 5821122
                  (.unit false 18 5849794
                  (.unit true 6 6631809
                  (.unit false 12 9003714
                  (.unit true 7 9536261
                  (.unit true 17 8201025
                  (.unit false 14 9503298
                  (.unit true 15 7664513
                  (.contra false 7410370)))))))))
                  (.branch 10
                    (.unit false 12 8741634
                    (.unit true 7 9536261
                    (.branch 13
                      (.unit false 3 8745795
                      (.unit true 6 3182979
                      (.unit true 8 2380033
                      (.unit false 14 4235778
                      (.unit true 17 7672579
                      (.contra false 9532230))))))
                      (.unit true 17 7934788
                      (.unit true 8 10260801
                      (.unit false 18 5317250
                      (.unit true 6 6365958
                      (.contra false 8479750))))))))
                    (.unit true 14 7701125
                    (.unit true 6 2646337
                    (.unit true 8 2658625
                    (.contra false 9765378))))))
                (.unit true 3 6312193
                (.unit true 15 6373697
                (.unit true 18 6652225
                (.unit false 14 7443331
                (.unit true 10 7701125
                (.unit false 7 7443075
                (.unit true 12 9536261
                (.unit false 6 5579139
                (.unit true 13 9757121
                (.contra false 8241987)))))))))))))
            (.branch 8
              (.branch 13
                (.unit false 19 8475458
                (.branch 20
                  (.unit false 9 5821122
                  (.branch 10
                    (.unit false 3 8745795
                    (.unit false 12 5816962
                    (.unit true 6 3182979
                    (.unit true 15 7140099
                    (.contra false 6070786)))))
                    (.branch 15
                      (.unit false 17 7934914
                      (.unit true 7 7148161
                      (.contra false 7955399)))
                      (.unit true 18 8991361
                      (.unit true 5 7418436
                      (.unit false 7 6635970
                      (.unit true 17 7148161
                      (.contra false 6890309))))))))
                  (.unit true 3 6373633
                  (.branch 5
                    (.unit false 6 10518850
                    (.unit false 10 10527042
                    (.unit true 14 5300868
                    (.unit false 18 6611651
                    (.unit true 9 5321345
                    (.contra false 8966466))))))
                    (.unit true 18 6652225
                    (.unit false 14 6611651
                    (.unit true 10 7701125
                    (.contra false 9228930))))))))
                (.branch 14
                  (.branch 3
                    (.unit false 6 9232771
                    (.unit false 19 5825219
                    (.unit false 18 6611651
                    (.unit true 12 6365958
                    (.unit true 5 6631809
                    (.branch 9
                      (.unit false 7 3707330
                      (.unit true 17 6918593
                      (.contra false 7672579)))
                      (.unit true 7 9016327
                      (.unit false 15 7426951
                      (.contra true 7418692)))))))))
                    (.branch 20
                      (.branch 12
                        (.unit false 6 9757186
                        (.unit false 10 5816962
                        (.unit true 7 10514689
                        (.unit false 15 7426951
                        (.unit false 18 8491911
                        (.unit false 9 9003714
                        (.unit true 5 2646337
                        (.unit false 19 9536261
                        (.contra true 8991361)))))))))
                        (.unit true 15 7406401
                        (.unit false 7 7426951
                        (.unit false 6 7422854
                        (.unit true 10 10514689
                        (.unit false 5 5304965
                        (.contra true 3436929)))))))
                      (.unit true 10 8745795
                      (.unit true 19 6373633
                      (.unit false 12 6349570
                      (.unit true 15 7406401
                      (.unit false 7 7426951
                      (.contra true 7958979))))))))
                  (.unit true 15 7664513
                  (.branch 17
                    (.branch 9
                      (.unit false 18 9016392
                      (.unit false 6 7410370
                      (.unit false 19 7447234
                      (.unit true 12 6365958
                      (.unit true 5 6631809
                      (.unit false 20 9003714
                      (.unit true 3 6373633
                      (.unit true 7 9757121
                      (.unit false 10 2650434
                      (.contra true 5300868))))))))))
                      (.branch 20
                        (.branch 5
                          (.unit false 10 5304965
                          (.unit false 6 9790149
                          (.unit true 3 3711233
                          (.unit false 18 6635842
                          (.unit true 7 9016327
                          (.contra false 5796162))))))
                          (.unit true 10 10264897
                          (.unit false 18 9257602
                          (.contra true 4772420))))
                        (.unit true 7 7959431
                        (.unit true 10 7922305
                        (.unit false 18 8754119
                        (.unit true 5 4772420
                        (.contra false 7410114)))))))
                    (.unit true 9 7934788
                    (.unit true 12 7136065
                    (.unit true 3 7934849
                    (.unit false 6 3182979
                    (.unit false 20 9003714
                    (.unit true 7 9757121
                    (.unit false 19 6353667
                    (.unit true 10 5300868
                    (.unit false 5 2650434
                    (.unit true 18 6652225
                    (.contra false 7414403)))))))))))))))
              (.unit true 12 4243972
              (.branch 9
                (.unit false 20 9003714
                (.branch 19
                  (.unit false 13 6345410
                  (.unit false 10 8737538
                  (.unit true 3 8745795
                  (.unit false 15 6353667
                  (.unit true 5 5304965
                  (.unit false 7 9536261
                  (.contra true 9503233)))))))
                  (.unit true 3 6373633
                  (.unit false 6 3182979
                  (.unit true 15 7172612
                  (.branch 14
                    (.unit false 7 7426951
                    (.unit false 17 8196994
                    (.contra true 6324673)))
                    (.unit true 10 9757188
                    (.branch 13
                      (.unit false 17 7934914
                      (.unit false 18 8999683
                      (.unit true 5 6652225
                      (.unit true 7 6918593
                      (.contra false 3174722)))))
                      (.unit true 7 3703233
                      (.unit false 5 3174722
                      (.contra true 5300609)))))))))))
                (.branch 7
                  (.branch 5
                    (.unit false 19 9536261
                    (.branch 10
                      (.unit false 3 3174722
                      (.unit true 20 6373633
                      (.contra false 8741634)))
                      (.unit true 18 5022273
                      (.unit false 14 8491911
                      (.unit true 20 8995457
                      (.unit false 3 6582594
                      (.unit false 13 6635970
                      (.unit true 17 7934788
                      (.unit true 6 5046659
                      (.contra false 5837509))))))))))
                    (.unit true 3 2380033
                    (.unit true 10 2658625
                    (.unit true 13 10260801
                    (.unit false 20 8745795
                    (.branch 15
                      (.unit false 17 7934914
                      (.unit true 18 9016392
                      (.contra false 7393923)))
                      (.unit true 19 6373697
                      (.unit false 14 6349570
                      (.unit false 17 6914882
                      (.unit true 18 9016392
                      (.unit false 6 6365958
                      (.contra true 8995717))))))))))))
                  (.unit true 15 4231681
                  (.unit true 17 4493825
                  (.unit false 13 7934914
                  (.unit true 5 10260801
                  (.unit false 6 5837509
                  (.unit true 3 2126081
                  (.unit true 14 3703233
                  (.contra false 8196994)))))))))))))
          (.branch 15
            (.branch 7
              (.unit false 14 7426951
              (.branch 13
                (.unit false 17 7934914
                (.branch 6
                  (.unit false 8 7426886
                  (.unit false 9 9028422
                  (.unit true 18 9016392
                  (.unit false 3 7426435
                  (.unit true 5 2380033
                  (.unit false 20 6635970
                  (.unit true 12 9007811
                  (.contra false 7938821))))))))
                  (.branch 20
                    (.unit false 8 7955399
                    (.unit true 3 4514179
                    (.unit false 10 8745795
                    (.unit true 5 2908481
                    (.unit true 16 7148225
                    (.contra false 7958978))))))
                    (.unit true 3 6910339
                    (.unit true 12 7697158
                    (.branch 10
                      (.unit false 5 3174722
                      (.unit false 18 7393923
                      (.unit true 19 6652225
                      (.unit false 9 8737538
                      (.contra true 10035780)))))
                      (.unit true 5 2908481
                      (.unit false 19 9536261
                      (.contra true 6349444)))))))))
                (.branch 10
                  (.branch 5
                    (.unit false 20 5304965
                    (.branch 12
                      (.unit false 19 9536261
                      (.unit false 3 3174722
                      (.unit true 16 6373633
                      (.unit false 17 10011074
                      (.unit true 6 6910339
                      (.contra false 7430918))))))
                      (.unit true 19 6345473
                      (.unit false 17 6914498
                      (.unit true 9 7934788
                      (.unit true 18 6873921
                      (.contra false 8750021)))))))
                    (.branch 18
                      (.unit false 3 7443075
                      (.branch 8
                        (.unit false 20 9257602
                        (.unit true 19 6312193
                        (.unit false 17 8754119
                        (.unit true 6 6910339
                        (.unit true 9 7934788
                        (.contra false 9012166))))))
                        (.unit true 9 2380033
                        (.unit false 16 9016327
                        (.contra true 4239875)))))
                      (.unit true 9 4772420
                      (.unit true 19 7942465
                      (.unit false 17 6894146
                      (.unit true 12 6873921
                      (.contra false 8737538)))))))
                  (.branch 3
                    (.branch 5
                      (.branch 20
                        (.unit false 18 6582594
                        (.unit false 17 5796162
                        (.unit true 9 7934788
                        (.unit true 12 6873921
                        (.unit false 6 3182979
                        (.unit true 16 7148225
                        (.contra false 10052034)))))))
                        (.branch 19
                          (.unit false 12 9536261
                          (.unit false 16 6377794
                          (.unit true 17 7136065
                          (.contra false 6914370))))
                          (.unit true 9 5288577
                          (.unit true 12 6345473
                          (.unit false 6 3182979
                          (.contra true 6349444))))))
                      (.unit true 19 7701125
                      (.unit true 6 2908481
                      (.unit true 9 10264897
                      (.unit false 12 3182979
                      (.unit false 17 7447106
                      (.unit true 18 6873921
                      (.contra false 6377859))))))))
                    (.unit true 19 8708353
                    (.unit true 17 8773889
                    (.unit false 5 6914498
                    (.unit true 9 10264897
                    (.contra false 7447106)))))))))
              (.branch 3
                (.branch 18
                  (.branch 6
                    (.unit false 12 5579139
                    (.unit false 19 6377859
                    (.unit true 5 9536261
                    (.unit false 20 6635842
                    (.unit true 13 6345473
                    (.unit true 8 8471297
                    (.contra false 7897410)))))))
                    (.branch 5
                      (.unit false 20 6635842
                      (.branch 13
                        (.unit false 17 7934914
                        (.unit false 10 7414595
                        (.unit true 16 7148225
                        (.contra false 7975234))))
                        (.unit true 14 9757121
                        (.branch 19
                          (.unit false 10 7701125
                          (.unit false 16 6377794
                          (.unit true 17 7148225
                          (.contra false 6914370))))
                          (.unit true 12 9753025
                          (.unit false 17 8196994
                          (.contra true 6894406)))))))
                      (.unit true 10 2908481
                      (.unit true 12 3174785
                      (.unit false 13 8241987
                      (.branch 19
                        (.unit false 14 6349570
                        (.unit true 8 3703233
                        (.unit true 20 9757121
                        (.contra false 5292674))))
                        (.unit true 8 9274053
                        (.unit false 20 5292674
                        (.contra true 9797953)))))))))
                  (.unit true 14 8491911
                  (.branch 12
                    (.unit false 17 8196994
                    (.branch 9
                      (.unit false 6 3182979
                      (.unit true 19 6918593
                      (.contra false 6353667)))
                      (.unit true 13 7934788
                      (.unit true 16 9016327
                      (.contra false 7668610)))))
                    (.branch 19
                      (.branch 5
                        (.unit false 10 7701125
                        (.unit false 16 6377794
                        (.unit true 8 4243972
                        (.unit true 9 9016327
                        (.unit false 17 6914370
                        (.unit true 6 7148225
                        (.contra false 9789955)))))))
                        (.unit true 6 3174785
                        (.branch 13
                          (.unit false 17 7934914
                          (.unit false 16 5845379
                          (.contra true 4505921)))
                          (.unit true 17 8201025
                          (.unit false 20 6910339
                          (.contra true 7967493))))))
                      (.unit true 5 9536261
                      (.unit true 6 6365958
                      (.unit true 13 6607617
                      (.unit false 17 7934914
                      (.unit true 8 6918657
                      (.unit false 16 9765378
                      (.unit false 20 10056195
                      (.contra true 8237764))))))))))))
                (.unit true 8 10518785
                (.branch 10
                  (.branch 20
                    (.unit false 5 5304965
                    (.unit false 12 5816962
                    (.unit true 6 3174785
                    (.unit false 18 9257602
                    (.unit true 14 8491911
                    (.contra false 7422854))))))
                    (.unit true 16 10318275
                    (.branch 6
                      (.unit false 14 4235778
                      (.unit true 18 8491911
                      (.contra false 4760066)))
                      (.unit true 17 6910339
                      (.unit false 13 7934914
                      (.unit true 14 9757121
                      (.unit false 18 9249410
                      (.unit false 12 7406466
                      (.unit true 9 3182979
                      (.unit true 19 6365958
                      (.contra false 7680642)))))))))))
                  (.unit true 6 10514689
                  (.unit true 14 3711427
                  (.unit false 16 9765378
                  (.unit true 20 10318275
                  (.contra false 7422854)))))))))
            (.branch 16
              (.branch 14
                (.branch 8
                  (.unit false 6 9765378
                  (.branch 5
                    (.unit false 13 9261893
                    (.branch 19
                      (.unit false 10 7701125
                      (.unit false 3 6377794
                      (.unit true 20 8745795
                      (.unit true 7 10514689
                      (.contra false 6115778)))))
                      (.unit true 9 7418692
                      (.unit false 7 4231618
                      (.unit true 12 9753025
                      (.unit true 17 7943108
                      (.contra false 8233861)))))))
                    (.unit true 10 2908481
                    (.branch 19
                      (.unit false 12 6349570
                      (.unit true 17 10011009
                      (.contra false 6914690)))
                      (.unit true 20 6373697
                      (.unit false 12 5816962
                      (.unit true 18 6365958
                      (.contra false 5317250))))))))
                  (.branch 19
                    (.branch 5
                      (.unit false 3 6377794
                      (.unit true 7 10518785
                      (.unit false 12 9536261
                      (.unit false 9 4231618
                      (.contra true 9306369)))))
                      (.branch 3
                        (.branch 10
                          (.unit false 12 6349570
                          (.branch 13
                            (.unit false 6 5046659
                            (.unit true 7 3174785
                            (.unit true 17 10011009
                            (.contra false 9507459))))
                            (.unit true 9 10260801
                            (.unit true 7 3457345
                            (.unit false 18 9016327
                            (.unit true 17 8201025
                            (.contra false 6894146)))))))
                          (.unit true 20 5304965
                          (.unit true 6 2908481
                          (.unit false 17 6910339
                          (.unit true 9 2658625
                          (.unit false 7 9503298
                          (.unit true 18 6889985
                          (.contra false 6644099))))))))
                        (.unit true 7 2117889
                        (.unit true 9 2380033
                        (.unit false 18 9016327
                        (.unit false 20 9503298
                        (.contra true 7434755)))))))
                    (.unit true 7 5042692
                    (.unit true 20 6107652
                    (.unit false 9 9503298
                    (.unit true 13 8466948
                    (.unit false 3 7959555
                    (.unit true 5 2380033
                    (.unit false 18 6635970
                    (.unit true 10 5022273
                    (.unit false 12 3719618
                    (.contra true 9306369))))))))))))
                (.unit true 13 7664513
                (.branch 3
                  (.branch 5
                    (.unit false 19 6377794
                    (.unit false 8 10027523
                    (.unit true 7 5042692
                    (.unit true 20 6107652
                    (.unit false 10 8745795
                    (.unit false 18 6582594
                    (.contra true 8724996)))))))
                    (.branch 10
                      (.unit false 20 8745795
                      (.unit true 19 6373697
                      (.unit false 6 5046659
                      (.unit true 9 8995717
                      (.unit false 12 8737538
                      (.unit true 7 3174785
                      (.unit true 17 10011009
                      (.contra false 6894146))))))))
                      (.unit true 19 7701125
                      (.unit true 6 2908481
                      (.contra false 5845379)))))
                  (.unit true 18 8463235
                  (.branch 8
                    (.branch 10
                      (.unit false 6 4760066
                      (.unit false 20 5317250
                      (.unit true 17 6910339
                      (.contra false 9249410))))
                      (.unit true 7 3711427
                      (.unit false 9 9016327
                      (.unit true 5 10264897
                      (.unit false 20 6635970
                      (.unit true 19 5288577
                      (.unit false 12 9536261
                      (.contra true 8483587))))))))
                    (.unit true 7 10518785
                    (.unit false 9 9016327
                    (.unit true 5 2380033
                    (.unit false 20 6635970
                    (.unit true 6 8483395
                    (.unit true 12 8221379
                    (.contra false 7938821))))))))))))
              (.unit true 12 7406337
              (.branch 19
                (.branch 10
                  (.unit false 9 8737538
                  (.unit false 20 6382338
                  (.unit true 7 7160516
                  (.unit false 5 9536261
                  (.contra true 10289473)))))
                  (.unit true 17 7451329
                  (.branch 5
                    (.unit false 7 9536261
                    (.unit false 3 6914370
                    (.unit true 6 10514689
                    (.unit false 18 6365958
                    (.unit true 14 8491911
                    (.contra false 8205186))))))
                    (.unit true 20 5304965
                    (.unit true 6 2908481
                    (.unit false 3 6910339
                    (.unit false 18 6365958
                    (.unit true 13 7414595
                    (.unit true 14 8463235
                    (.unit false 8 9757186
                    (.unit true 7 2117889
                    (.contra false 9515782))))))))))))
                (.unit true 8 8487944
                (.branch 20
                  (.unit false 10 5816962
                  (.unit true 17 7451329
                  (.branch 14
                    (.unit false 6 9757186
                    (.unit true 5 2908481
                    (.unit false 9 8233861
                    (.unit true 18 8991361
                    (.unit false 3 6648130
                    (.unit true 7 10514689
                    (.unit false 13 6635970
                    (.contra true 5046659))))))))
                    (.unit true 13 7664513
                    (.unit true 5 7701125
                    (.unit true 18 7414660
                    (.contra false 6890309)))))))
                  (.unit true 3 6373633
                  (.unit true 5 6373697
                  (.branch 10
                    (.unit false 7 2650434
                    (.unit false 13 10527042
                    (.unit true 14 7664513
                    (.unit true 9 7160516
                    (.unit false 17 7672579
                    (.contra true 7943108))))))
                    (.unit true 9 5288577
                    (.unit false 6 3182979
                    (.unit true 17 7148225
                    (.unit false 14 7672579
                    (.contra true 5300868)))))))))))))))
        (.branch 17
          (.branch 15
            (.unit false 13 7934914
            (.branch 9
              (.branch 11
                (.unit false 6 7410370
                (.unit false 19 7447234
                (.branch 18
                  (.unit false 8 9016392
                  (.branch 14
                    (.unit false 7 8491911
                    (.unit true 3 2126081
                    (.contra false 7410563)))
                    (.unit true 7 3703233
                    (.unit false 16 9016327
                    (.contra true 7955329)))))
                  (.unit true 12 6365958
                  (.unit true 3 6643969
                  (.unit true 5 6631809
                  (.unit false 14 8196994
                  (.unit false 20 7409986
                  (.unit true 7 9757121
                  (.unit false 10 3174722
                  (.contra true 6349444)))))))))))
                (.unit true 10 8741569
                (.branch 19
                  (.unit false 7 6894146
                  (.branch 14
                    (.unit false 5 7701125
                    (.unit true 16 8475653
                    (.unit false 12 6873858
                    (.unit true 6 3174785
                    (.unit false 8 4235778
                    (.contra true 3457345))))))
                    (.unit true 18 8491911
                    (.unit false 8 9016392
                    (.contra true 7954945)))))
                  (.branch 8
                    (.unit false 18 9016392
                    (.unit true 3 6643969
                    (.unit true 12 6607617
                    (.unit false 6 3182979
                    (.unit true 5 6631809
                    (.unit false 7 2650434
                    (.unit true 14 8491911
                    (.contra false 8196994))))))))
                    (.unit true 16 8487944
                    (.unit true 3 9265859
                    (.unit true 5 9274181
                    (.unit false 20 5304965
                    (.unit true 12 6345473
                    (.contra false 8720706))))))))))
              (.branch 12
                (.branch 14
                  (.unit false 16 7406466
                  (.unit false 3 8196994
                  (.unit false 19 7447426
                  (.unit true 20 6373633
                  (.unit true 6 5845379
                  (.unit false 8 9757186
                  (.unit true 11 8487944
                  (.contra false 7697158))))))))
                  (.unit true 8 7955009
                  (.branch 10
                    (.branch 18
                      (.unit false 20 5292674
                      (.unit false 16 9249410
                      (.unit true 7 7959431
                      (.contra false 8754119))))
                      (.unit true 5 4772420
                      (.unit false 7 10011074
                      (.unit true 11 8491911
                      (.unit true 16 9016327
                      (.contra false 7410434))))))
                    (.unit true 11 8741569
                    (.unit true 5 10264897
                    (.unit true 20 6087297
                    (.unit false 3 8221187
                    (.unit false 6 9769669
                    (.contra true 3711233)))))))))
                (.unit true 8 8217153
                (.unit true 10 8217217
                (.unit true 18 8217409
                (.unit false 16 9249410
                (.unit false 20 9257602
                (.unit true 11 8475393
                (.unit false 7 8754119
                (.unit true 3 7958979
                (.unit false 14 7410563
                (.contra true 7959431)))))))))))))
            (.branch 7
              (.branch 19
                (.branch 10
                  (.unit false 9 6894146
                  (.branch 12
                    (.unit false 5 9536261
                    (.unit false 14 6873858
                    (.unit true 13 7664513
                    (.unit false 6 9515782
                    (.unit true 16 7430529
                    (.unit true 20 8995717
                    (.unit false 3 8745795
                    (.unit true 8 2380033
                    (.contra false 8757890)))))))))
                    (.branch 13
                      (.branch 6
                        (.unit false 11 8467266
                        (.unit true 20 8475393
                        (.contra false 6894406)))
                        (.unit true 3 3182979
                        (.unit false 20 8745795
                        (.unit true 11 8475393
                        (.unit true 16 7431169
                        (.unit false 8 8487944
                        (.unit false 14 7668546
                        (.contra true 9257734))))))))
                      (.unit true 14 7664513
                      (.unit false 5 7701125
                      (.unit true 8 10260801
                      (.unit true 18 8217409
                      (.unit false 11 8491911
                      (.unit true 16 8475653
                      (.contra false 9249410))))))))))
                  (.unit true 11 8741569
                  (.branch 6
                    (.unit false 13 8467266
                    (.unit true 14 7664513
                    (.unit false 18 8491911
                    (.branch 12
                      (.unit false 5 9536261
                      (.unit true 20 5304965
                      (.contra false 7697158)))
                      (.unit true 9 8217217
                      (.unit false 5 6853058
                      (.unit true 20 5304965
                      (.unit false 3 6910339
                      (.contra true 7414595)))))))))
                    (.branch 16
                      (.unit false 8 8487944
                      (.branch 14
                        (.unit false 18 8491911
                        (.unit true 12 9278084
                        (.unit false 5 9536261
                        (.unit true 20 5304965
                        (.unit true 9 2646337
                        (.contra false 9503298))))))
                        (.unit true 13 7664513
                        (.unit true 18 4776452
                        (.unit false 9 9016327
                        (.unit true 5 2646337
                        (.unit false 12 9536261
                        (.unit true 3 3182979
                        (.contra false 4747586)))))))))
                      (.unit true 5 7430529
                      (.unit false 12 9536261
                      (.contra true 7431169)))))))
                (.branch 20
                  (.branch 18
                    (.branch 16
                      (.unit false 9 9016327
                      (.unit false 5 7180738
                      (.unit true 13 7393860
                      (.unit true 10 7418436
                      (.unit false 3 8745795
                      (.unit true 8 2380033
                      (.contra false 5317250)))))))
                      (.branch 12
                        (.branch 5
                          (.unit false 10 10011074
                          (.unit true 11 8741569
                          (.unit false 14 8491911
                          (.unit true 13 7664513
                          (.contra false 6635970)))))
                          (.unit true 11 8475653
                          (.unit false 14 8491911
                          (.unit true 13 7664513
                          (.unit true 10 7701125
                          (.contra false 8491778))))))
                        (.unit true 8 4243972
                        (.unit false 9 9016392
                        (.unit true 10 9003649
                        (.unit true 11 7406337
                        (.unit false 14 8491911
                        (.unit true 13 7664513
                        (.unit false 3 8745795
                        (.contra true 6353667))))))))))
                    (.unit true 3 6643969
                    (.unit false 6 6910339
                    (.unit true 12 6365958
                    (.branch 10
                      (.unit false 13 8745795
                      (.unit true 14 7664513
                      (.contra false 5313155)))
                      (.unit true 11 8741569
                      (.unit true 9 8991361
                      (.unit false 8 9007811
                      (.unit false 14 8483587
                      (.contra true 4776452))))))))))
                  (.unit true 3 6385921
                  (.unit true 5 6373697
                  (.branch 10
                    (.unit false 8 2650434
                    (.unit false 12 3174722
                    (.unit true 16 4243972
                    (.unit true 11 8471297
                    (.branch 14
                      (.unit false 9 4231618
                      (.unit true 13 8217153
                      (.contra false 7668546)))
                      (.unit true 13 7664513
                      (.unit false 6 4247939
                      (.contra true 9257734))))))))
                    (.unit true 11 8741569
                    (.unit true 14 7439236
                    (.unit false 18 8491911
                    (.unit true 9 5321345
                    (.unit false 12 3707330
                    (.unit true 6 6365958
                    (.unit false 8 10518850
                    (.unit true 16 4243972
                    (.contra false 4231618))))))))))))))
              (.unit true 14 7426951
              (.branch 3
                (.branch 11
                  (.branch 6
                    (.unit false 20 6910339
                    (.unit false 8 4514179
                    (.unit true 16 9503233
                    (.unit false 13 7668546
                    (.contra true 7955399)))))
                    (.unit true 16 7430593
                    (.unit true 13 9789889
                    (.contra false 7668546))))
                  (.unit true 10 8741569
                  (.unit true 8 9499140
                  (.unit true 18 5829316
                  (.unit false 16 9249410
                  (.unit true 5 8475653
                  (.unit true 6 7430593
                  (.contra false 2654530))))))))
                (.unit true 18 10576129
                (.branch 8
                  (.unit false 9 9016392
                  (.branch 6
                    (.branch 12
                      (.unit false 19 6365958
                      (.unit true 20 6385921
                      (.contra false 9757186)))
                      (.unit true 19 6353667
                      (.unit false 11 9777666
                      (.unit true 10 8741569
                      (.unit false 5 7701125
                      (.unit true 16 8475653
                      (.contra false 4235778)))))))
                    (.unit true 10 10514689
                    (.unit true 16 7430593
                    (.contra false 9249410)))))
                  (.unit true 5 2117889
                  (.unit true 6 2126081
                  (.unit true 11 10518785
                  (.branch 20
                    (.unit false 9 8995522
                    (.unit true 16 4231681
                    (.unit false 13 7713602
                    (.unit true 12 8217153
                    (.contra false 9769669)))))
                    (.unit true 19 6385921
                    (.unit false 10 7701125
                    (.unit true 13 8745795
                    (.contra false 8467266))))))))))))))
          (.branch 18
            (.branch 5
              (.branch 20
                (.branch 7
                  (.unit false 3 6582594
                  (.unit false 13 6635970
                  (.unit true 9 7934788
                  (.unit false 16 9016327
                  (.unit true 14 7934849
                  (.unit false 11 8491911
                  (.unit true 10 8741569
                  (.unit false 15 5304965
                  (.contra true 7971780)))))))))
                  (.branch 15
                    (.unit false 10 5304965
                    (.unit true 11 8741569
                    (.unit false 3 6635842
                    (.unit true 14 4497859
                    (.unit false 9 8995522
                    (.unit true 13 7934788
                    (.unit true 16 7148161
                    (.contra false 7664450))))))))
                    (.unit true 14 7426951
                    (.unit true 11 6877892
                    (.unit false 9 8995522
                    (.unit true 13 7934788
                    (.unit false 16 7713602
                    (.unit true 8 4231681
                    (.unit true 10 7148161
                    (.contra false 6103685))))))))))
                (.branch 3
                  (.branch 10
                    (.branch 8
                      (.unit false 7 2650434
                      (.unit false 6 2654530
                      (.unit false 13 10527042
                      (.unit true 14 9757121
                      (.unit false 19 7701125
                      (.contra true 6894406))))))
                      (.branch 13
                        (.unit false 15 7414595
                        (.branch 7
                          (.unit false 12 3174722
                          (.unit true 16 4243972
                          (.unit false 9 9016327
                          (.unit true 11 8475393
                          (.contra false 4747586)))))
                          (.unit true 14 7426951
                          (.unit false 19 7701125
                          (.unit true 16 9503233
                          (.unit false 11 7668546
                          (.contra true 5042692)))))))
                        (.unit true 9 7934788
                        (.branch 7
                          (.unit false 16 9016327
                          (.unit true 12 4243972
                          (.contra false 3174722)))
                          (.unit true 14 7954945
                          (.unit false 19 7701125
                          (.unit true 6 6894406
                          (.unit false 12 3182979
                          (.contra true 5587457)))))))))
                    (.unit true 11 8741569
                    (.branch 16
                      (.branch 13
                        (.unit false 14 7668546
                        (.unit false 8 4239875
                        (.unit true 6 9757188
                        (.unit false 19 7942531
                        (.unit true 9 8995457
                        (.unit false 12 3182979
                        (.unit false 7 9016327
                        (.contra true 8225671))))))))
                        (.unit true 9 7934788
                        (.unit false 7 9016327
                        (.unit false 14 7713474
                        (.unit true 6 9757121
                        (.unit false 12 3182979
                        (.contra true 7959361)))))))
                      (.unit true 6 9781892
                      (.unit false 8 10518850
                      (.unit true 12 4243972
                      (.unit false 9 3182979
                      (.unit true 13 7934788
                      (.unit true 7 4493825
                      (.contra false 7938821))))))))))
                  (.unit true 6 6910339
                  (.unit true 19 6385921
                  (.unit false 12 6365958
                  (.branch 11
                    (.unit false 13 7963333
                    (.unit true 10 8745795
                    (.unit true 9 7934788
                    (.unit false 14 7701125
                    (.unit true 15 7664513
                    (.contra false 8750021))))))
                    (.unit true 10 8741569
                    (.unit false 14 7701125
                    (.unit true 9 8475393
                    (.unit true 15 7672707
                    (.contra false 8750021)))))))))))
              (.unit true 16 7168321
              (.unit true 9 10314049
              (.unit false 7 9016327
              (.branch 11
                (.unit false 14 7713474
                (.unit true 15 7426951
                (.branch 19
                  (.unit false 8 8487944
                  (.unit true 3 2117889
                  (.unit true 13 7954945
                  (.contra false 7975618))))
                  (.unit true 10 7701125
                  (.unit true 12 9536261
                  (.unit false 6 7152386
                  (.unit true 3 7700931
                  (.unit false 13 8241987
                  (.unit true 8 3703233
                  (.unit true 20 9757121
                  (.contra false 5292674)))))))))))
                (.unit true 10 8741569
                (.unit true 15 6877892
                (.branch 6
                  (.unit false 8 4760066
                  (.unit true 3 2117889
                  (.unit false 12 3182979
                  (.unit true 19 9536261
                  (.contra false 9773635)))))
                  (.unit true 12 3174785
                  (.branch 3
                    (.unit false 19 7140099
                    (.unit false 13 8241987
                    (.contra true 9798341)))
                    (.unit true 20 6910339
                    (.unit true 8 2117889
                    (.contra false 5292674)))))))))))))
            (.unit true 3 6906113
            (.unit true 5 6906177
            (.unit true 8 6907009
            (.branch 10
              (.unit false 7 2650434
              (.unit false 6 2654530
              (.unit true 19 6918593
              (.unit false 14 7701125
              (.unit true 15 7426951
              (.unit false 20 5304965
              (.unit true 11 8491911
              (.unit false 16 8487944
              (.contra true 7164353)))))))))
              (.unit true 11 8741569
              (.unit false 6 10518850
              (.branch 16
                (.unit false 19 8487944
                (.unit true 12 6365958
                (.unit true 7 6918593
                (.unit false 13 4239875
                (.unit true 9 7934788
                (.unit false 14 3707330
                (.unit true 15 7664513
                (.unit false 20 8221187
                (.contra true 6349444)))))))))
                (.unit true 9 7185025
                (.unit true 12 9765508
                (.unit false 20 9007811
                (.contra true 9781892)))))))))))))))
    (.branch 4
      (.branch 21
        (.branch 17
          (.branch 13
            (.unit false 9 7934788
            (.branch 8
              (.unit false 18 6640132
              (.branch 16
                (.unit false 12 4243972
                (.unit false 5 6902597
                (.branch 6
                  (.unit false 14 9266054
                  (.unit true 7 3707330
                  (.unit false 15 7426886
                  (.unit true 20 7435141
                  (.unit false 10 9781892
                  (.unit true 19 7701125
                  (.contra false 6894406)))))))
                  (.unit true 3 3182979
                  (.unit true 19 6365958
                  (.unit false 11 8487944
                  (.unit true 7 9990273
                  (.unit true 10 3190913
                  (.unit false 20 8745795
                  (.unit true 14 8995522
                  (.contra false 4497859)))))))))))
                (.unit true 7 9016327
                (.branch 15
                  (.unit false 14 7426951
                  (.unit true 11 7713474
                  (.contra false 9499140)))
                  (.branch 19
                    (.branch 11
                      (.unit false 3 9265859
                      (.unit false 5 9274181
                      (.unit true 20 6635842
                      (.unit false 12 9270020
                      (.unit true 6 3182979
                      (.contra false 6894406))))))
                      (.unit true 14 7713474
                      (.branch 10
                        (.unit false 5 7701125
                        (.unit false 3 4497859
                        (.unit true 20 6635842
                        (.unit false 6 9757188
                        (.unit true 12 3182979
                        (.contra false 8225671))))))
                        (.unit true 12 3190913
                        (.unit false 5 9536261
                        (.unit true 6 10006913
                        (.contra false 9515782)))))))
                    (.unit true 10 8991361
                    (.unit true 3 7418049
                    (.unit false 20 8745795
                    (.unit true 5 6635649
                    (.unit false 6 3449219
                    (.unit true 12 6365958
                    (.contra false 5837445))))))))))))
              (.branch 7
                (.branch 11
                  (.unit false 15 6877892
                  (.branch 6
                    (.unit false 19 7942982
                    (.unit false 10 5575300
                    (.unit true 18 9216129
                    (.unit false 14 8491911
                    (.unit true 5 7701125
                    (.contra false 5837508))))))
                    (.branch 14
                      (.unit false 18 8491911
                      (.unit true 10 9216129
                      (.unit false 3 3711427
                      (.unit true 12 3182979
                      (.contra false 8737476)))))
                      (.unit true 20 7684998
                      (.branch 3
                        (.unit false 10 8745795
                        (.unit true 16 4235778
                        (.contra false 7958979)))
                        (.unit true 12 3182979
                        (.unit true 5 10772673
                        (.unit false 16 8475653
                        (.unit true 10 4235778
                        (.contra false 5837445))))))))))
                  (.unit true 10 2924673
                  (.branch 3
                    (.unit false 20 8745795
                    (.unit false 6 3449219
                    (.unit false 14 4497859
                    (.unit true 18 8995522
                    (.unit false 15 7442883
                    (.contra true 7684998))))))
                    (.branch 12
                      (.unit false 5 5837445
                      (.unit true 6 10772673
                      (.unit false 16 9765508
                      (.unit true 19 8487944
                      (.contra false 9515782)))))
                      (.unit true 6 3182979
                      (.unit true 20 9007811
                      (.contra false 9532230)))))))
                (.unit true 6 2392193
                (.unit true 10 2658433
                (.unit true 16 9474177
                (.unit false 3 8716675
                (.unit false 12 9765508
                (.unit false 20 9781892
                (.unit true 11 9007811
                (.contra false 8479750)))))))))))
            (.branch 15
              (.branch 11
                (.unit false 7 6877892
                (.unit false 6 8475588
                (.branch 5
                  (.unit false 16 8475653
                  (.branch 14
                    (.branch 9
                      (.unit false 12 6902340
                      (.unit true 19 9753025
                      (.unit false 10 7701125
                      (.unit true 3 4247939
                      (.unit false 8 5825219
                      (.unit true 18 4760066
                      (.contra false 7410563)))))))
                      (.unit true 18 9016327
                      (.unit true 8 2392193
                      (.contra false 6906372))))
                    (.unit true 8 9732225
                    (.unit true 12 3723713
                    (.unit true 20 9757121
                    (.unit false 10 5304965
                    (.unit true 3 4247939
                    (.contra false 8221187))))))))
                  (.unit true 8 2125953
                  (.unit true 12 9990273
                  (.unit false 16 4243972
                  (.branch 20
                    (.unit false 3 8221379
                    (.unit true 10 4247939
                    (.unit false 19 6107652
                    (.unit true 18 6582657
                    (.contra false 8479492)))))
                    (.unit true 14 9757121
                    (.unit true 18 6635970
                    (.contra false 6906372))))))))))
                (.branch 12
                  (.branch 9
                    (.unit false 5 6902340
                    (.branch 3
                      (.unit false 6 3182979
                      (.unit false 19 6353667
                      (.unit true 18 6631809
                      (.unit false 8 9016392
                      (.contra true 9274053)))))
                      (.branch 8
                        (.unit false 16 4243972
                        (.unit false 18 9016392
                        (.unit true 14 7668546
                        (.unit false 7 7426951
                        (.contra true 4747586)))))
                        (.unit true 6 10772673
                        (.unit true 10 10527042
                        (.unit true 16 4239875
                        (.contra false 9765508)))))))
                    (.branch 10
                      (.branch 16
                        (.unit false 8 4243972
                        (.unit false 6 9765508
                        (.unit true 7 2392193
                        (.unit false 5 5837445
                        (.unit true 3 10772673
                        (.unit false 18 7442883
                        (.unit true 19 6631809
                        (.contra false 8205251))))))))
                        (.branch 14
                          (.unit false 7 7426951
                          (.unit true 18 9016327
                          (.unit true 8 9474177
                          (.contra false 5841412))))
                          (.unit true 18 7713474
                          (.unit true 3 7668546
                          (.unit false 6 5579139
                          (.unit false 7 7442883
                          (.unit true 20 9757121
                          (.unit false 5 5304965
                          (.contra true 4231618)))))))))
                      (.unit true 8 2924673
                      (.unit false 16 4243972
                      (.unit true 20 8958081
                      (.branch 14
                        (.unit false 7 7426951
                        (.unit true 18 9016327
                        (.contra false 6906372)))
                        (.unit true 18 7713474
                        (.unit true 3 7668546
                        (.unit false 6 6910339
                        (.unit true 5 10006913
                        (.contra false 7434755)))))))))))
                  (.unit true 10 3457153
                  (.unit true 14 3723393
                  (.unit false 7 7426951
                  (.unit true 19 8441985
                  (.unit false 5 7701125
                  (.unit true 6 9990273
                  (.unit false 20 6349444
                  (.unit true 18 6635970
                  (.contra false 7414660)))))))))))
              (.unit true 14 7664513
              (.branch 18
                (.unit false 8 6906372
                (.branch 7
                  (.unit false 11 8491911
                  (.unit false 3 6640067
                  (.branch 12
                    (.branch 5
                      (.unit false 19 9536261
                      (.unit true 16 8487944
                      (.unit false 9 9016327
                      (.unit true 10 2924673
                      (.contra false 5837445)))))
                      (.unit true 6 10772673
                      (.unit false 19 6365958
                      (.unit true 16 8487944
                      (.unit false 9 9016327
                      (.unit true 10 2924673
                      (.contra false 9765508)))))))
                    (.unit true 10 3457153
                    (.unit true 19 8441985
                    (.unit false 5 7701125
                    (.unit true 6 10772673
                    (.unit true 16 7394049
                    (.unit true 20 8221187
                    (.contra false 5300868))))))))))
                  (.branch 5
                    (.branch 9
                      (.unit false 10 4776516
                      (.unit false 20 10035780
                      (.unit true 3 8745795
                      (.unit true 16 9503233
                      (.unit false 11 8475653
                      (.unit true 12 3457153
                      (.contra false 7672579)))))))
                      (.unit true 6 2392193
                      (.unit true 10 2658433
                      (.unit false 19 7701125
                      (.unit true 16 9474177
                      (.unit false 11 8475653
                      (.unit true 12 8441985
                      (.contra false 9765508))))))))
                    (.unit true 6 2125953
                    (.unit true 20 7422789
                    (.unit false 3 6910339
                    (.unit true 10 2650434
                    (.unit false 16 5300868
                    (.contra true 4227265)))))))))
                (.branch 10
                  (.branch 12
                    (.branch 7
                      (.unit false 3 4497859
                      (.unit false 5 5837445
                      (.unit true 20 6635842
                      (.unit false 19 8225671
                      (.unit true 6 6631809
                      (.unit false 16 5300868
                      (.contra true 5046465)))))))
                      (.branch 5
                        (.unit false 9 6902340
                        (.unit true 16 9016327
                        (.contra false 7168645)))
                        (.unit true 20 6635970
                        (.branch 6
                          (.unit false 3 6910339
                          (.unit false 16 5300868
                          (.contra true 10813633)))
                          (.unit true 8 2125953
                          (.unit false 16 4243972
                          (.unit true 9 9016327
                          (.contra false 8737540))))))))
                    (.branch 3
                      (.unit false 7 4497859
                      (.branch 6
                        (.unit false 20 6910339
                        (.unit true 5 6635970
                        (.unit false 19 7701125
                        (.unit true 11 8441985
                        (.unit false 16 8475653
                        (.unit true 8 9503233
                        (.contra false 3715459)))))))
                        (.unit true 19 6365958
                        (.unit false 5 7701125
                        (.contra true 9990273)))))
                      (.unit true 16 7406401
                      (.unit true 6 8200579
                      (.unit false 20 5300868
                      (.unit true 5 6635842
                      (.unit false 19 7701125
                      (.unit false 11 8475653
                      (.contra true 8441985)))))))))
                  (.branch 3
                    (.branch 20
                      (.unit false 6 6910339
                      (.branch 9
                        (.unit false 12 7709443
                        (.unit true 19 6365958
                        (.unit true 11 3457153
                        (.unit false 8 5825219
                        (.unit true 16 4760066
                        (.unit false 5 8475653
                        (.unit true 7 2125953
                        (.contra false 7172547))))))))
                        (.unit true 8 9216129
                        (.unit true 19 8991361
                        (.unit false 11 5825219
                        (.unit true 12 3190913
                        (.unit false 16 4243972
                        (.unit true 7 9016327
                        (.contra false 7709123)))))))))
                      (.unit true 5 5304965
                      (.unit true 8 9257602
                      (.branch 11
                        (.unit false 16 8475653
                        (.unit false 6 3715459
                        (.unit false 7 3715523
                        (.unit true 9 9016327
                        (.unit false 19 5825219
                        (.unit true 12 6365958
                        (.contra false 7672579)))))))
                        (.unit true 9 8958081
                        (.unit true 12 3457153
                        (.contra false 7672579)))))))
                    (.unit true 7 7393923
                    (.unit true 5 7414595
                    (.unit true 12 8241987
                    (.unit false 19 9536261
                    (.unit true 9 8991361
                    (.contra false 6902340))))))))))))
          (.branch 15
            (.branch 18
              (.branch 7
                (.unit false 14 7426951
                (.unit false 3 7442883
                (.unit false 11 5829316
                (.branch 13
                  (.branch 9
                    (.unit false 5 5820996
                    (.unit false 12 9003844
                    (.unit true 6 10011009
                    (.contra false 9028422))))
                    (.branch 12
                      (.branch 6
                        (.unit false 19 6365958
                        (.unit false 5 7938821
                        (.unit true 10 7701125
                        (.unit false 16 9765508
                        (.contra true 10817729)))))
                        (.unit true 20 6910339
                        (.unit true 8 4514179
                        (.contra false 7955399))))
                      (.unit true 10 3190913
                      (.unit true 5 7672579
                      (.unit false 20 5304965
                      (.contra true 8483587))))))
                  (.unit true 12 3723393
                  (.unit true 16 7934849
                  (.unit false 8 4243972
                  (.unit false 9 9016327
                  (.unit true 10 2924673
                  (.unit true 6 4514179
                  (.contra false 9765508)))))))))))
                (.branch 6
                  (.branch 19
                    (.unit false 12 6365958
                    (.unit false 3 6377859
                    (.branch 10
                      (.unit false 14 7414660
                      (.unit true 13 8183937
                      (.unit false 9 7418692
                      (.unit true 5 3707330
                      (.unit false 20 5304965
                      (.contra true 7709443))))))
                      (.unit true 5 3174722
                      (.branch 9
                        (.unit false 13 5820996
                        (.unit true 20 8745795
                        (.contra false 7438916)))
                        (.unit true 11 3190913
                        (.unit false 16 8475653
                        (.contra true 7148161))))))))
                    (.branch 12
                      (.unit false 3 5579139
                      (.branch 10
                        (.unit false 16 9765508
                        (.unit true 20 7160001
                        (.unit false 5 5304965
                        (.unit true 9 6853058
                        (.unit false 13 9003844
                        (.unit true 14 7934849
                        (.unit false 8 4776452
                        (.contra true 7110849))))))))
                        (.unit true 9 6894146
                        (.unit true 14 9507459
                        (.unit false 13 9003844
                        (.unit true 20 8745795
                        (.unit false 5 10035780
                        (.unit true 8 2650434
                        (.contra false 9257734)))))))))
                      (.unit true 5 9536261
                      (.branch 10
                        (.unit false 20 5304965
                        (.unit false 11 6615684
                        (.unit true 13 8441985
                        (.unit true 8 8471297
                        (.unit false 3 10015235
                        (.unit false 9 10015236
                        (.unit true 14 8483587
                        (.contra false 4776452))))))))
                        (.unit true 9 6894146
                        (.unit true 14 6873858
                        (.unit false 13 4772420
                        (.unit true 11 3457153
                        (.unit false 3 8463235
                        (.unit true 20 8745795
                        (.contra false 10035780)))))))))))
                  (.branch 8
                    (.branch 12
                      (.unit false 16 4243972
                      (.branch 10
                        (.unit false 14 5841412
                        (.branch 13
                          (.unit false 3 8241987
                          (.unit true 20 6910339
                          (.contra false 9265924)))
                          (.unit true 20 9757121
                          (.unit false 5 5304965
                          (.unit true 3 7934849
                          (.unit true 9 4231618
                          (.unit false 11 8221379
                          (.unit true 19 8467266
                          (.contra false 6353667)))))))))
                        (.unit true 9 7148161
                        (.unit true 11 7148225
                        (.unit false 13 9003844
                        (.unit true 3 4247939
                        (.unit false 14 6611651
                        (.unit true 20 9757121
                        (.contra false 8221379)))))))))
                      (.unit true 5 9990273
                      (.branch 13
                        (.unit false 9 10015236
                        (.unit true 3 3182979
                        (.unit false 10 10015235
                        (.unit true 11 3190913
                        (.unit false 16 8475653
                        (.contra true 7148161))))))
                        (.unit true 14 8183937
                        (.unit true 19 9753025
                        (.unit false 10 7701125
                        (.unit true 11 3457153
                        (.unit false 16 8475653
                        (.unit true 3 4247939
                        (.contra false 5825219))))))))))
                    (.unit true 5 2125953
                    (.unit true 9 2392193
                    (.unit true 14 9732225
                    (.unit false 13 4772420
                    (.unit false 10 4776516
                    (.unit false 20 10035780
                    (.contra true 9532230))))))))))
              (.branch 19
                (.branch 9
                  (.branch 13
                    (.unit false 5 7393860
                    (.unit false 6 7418692
                    (.unit false 11 8504132
                    (.unit true 12 10011009
                    (.unit false 3 6353667
                    (.unit true 20 6910339
                    (.unit true 8 10772673
                    (.unit false 16 4243972
                    (.unit true 10 10006913
                    (.contra false 9011972))))))))))
                    (.branch 12
                      (.unit false 3 6353667
                      (.branch 16
                        (.unit false 8 4243972
                        (.unit false 6 7164678
                        (.unit true 20 6910339
                        (.unit true 5 10772673
                        (.contra false 7438916)))))
                        (.unit true 14 7934849
                        (.unit false 7 7426951
                        (.branch 10
                          (.unit false 5 7701125
                          (.unit true 20 6582594
                          (.contra false 8745860)))
                          (.unit true 20 8745795
                          (.unit true 8 6889985
                          (.unit true 6 4247939
                          (.contra false 9257734)))))))))
                      (.unit true 14 8183937
                      (.unit false 7 7426951
                      (.unit true 5 8201025
                      (.unit false 10 7701125
                      (.unit true 11 3457153
                      (.unit true 8 6889985
                      (.unit false 3 5825219
                      (.unit true 20 8745795
                      (.contra false 6107652)))))))))))
                  (.unit true 8 9016392
                  (.unit true 16 7151745
                  (.unit false 11 8487944
                  (.unit false 20 7172612
                  (.unit true 7 5288514
                  (.unit false 14 7426951
                  (.contra true 8995522))))))))
                (.unit true 16 5054593
                (.unit true 20 5320833
                (.unit true 7 6893697
                (.unit false 14 7426951
                (.branch 12
                  (.unit false 8 4243972
                  (.unit true 9 9016392
                  (.unit false 11 7160516
                  (.unit false 6 7164678
                  (.contra true 9777666)))))
                  (.unit true 10 6873858
                  (.unit false 5 5304965
                  (.contra true 8205186))))))))))
            (.unit true 13 7934914
            (.branch 16
              (.branch 8
                (.unit false 12 4243972
                (.branch 14
                  (.unit false 5 9261893
                  (.unit false 6 9266054
                  (.unit true 7 9990273
                  (.unit true 11 10011009
                  (.unit false 18 8491911
                  (.unit true 19 6365958
                  (.contra false 8487944)))))))
                  (.unit true 3 8196994
                  (.unit true 19 7447426
                  (.unit false 11 8487944
                  (.unit false 6 5845379
                  (.unit true 5 10011009
                  (.contra false 10027523))))))))
                (.branch 9
                  (.branch 18
                    (.unit false 7 9016327
                    (.unit false 5 5820996
                    (.unit true 6 2125953
                    (.unit false 12 9003844
                    (.unit true 19 9536261
                    (.unit true 10 10011074
                    (.unit false 3 5046659
                    (.unit true 14 8196994
                    (.unit true 20 8221187
                    (.contra false 5300868))))))))))
                    (.branch 7
                      (.branch 20
                        (.unit false 3 7958979
                        (.unit false 11 7160516
                        (.unit true 14 7410563
                        (.contra false 7959431))))
                        (.unit true 19 5320833
                        (.unit true 10 9257602
                        (.unit true 3 6889665
                        (.unit false 6 3449219
                        (.unit false 12 9003779
                        (.contra true 7422466)))))))
                      (.unit true 19 6893697
                      (.unit true 10 6889985
                      (.branch 6
                        (.unit false 3 5046659
                        (.unit false 12 9765508
                        (.unit true 14 8196994
                        (.unit false 5 7701125
                        (.unit true 20 6582594
                        (.contra false 5300868))))))
                        (.unit true 5 2125953
                        (.unit false 14 7701125
                        (.contra true 9732225))))))))
                  (.unit true 18 9016392
                  (.branch 6
                    (.branch 19
                      (.unit false 12 6365958
                      (.unit false 3 5845379
                      (.unit true 14 8196994
                      (.branch 10
                        (.unit false 5 7701125
                        (.unit true 20 8221187
                        (.contra false 5300868)))
                        (.unit true 7 2658433
                        (.unit false 11 8491911
                        (.contra true 2924673)))))))
                      (.unit true 7 7447106
                      (.unit true 11 7447234
                      (.unit false 5 8475653
                      (.unit false 14 8491911
                      (.unit true 10 7701125
                      (.unit true 12 8205186
                      (.contra false 9765508))))))))
                    (.unit true 7 2392193
                    (.unit true 11 7410370
                    (.unit false 5 8475653
                    (.unit false 14 8491911
                    (.unit true 3 10772673
                    (.unit false 20 7958979
                    (.contra true 8995717)))))))))))
              (.unit true 14 4522113
              (.unit true 18 4788353
              (.unit true 11 7409793
              (.unit false 7 8491911
              (.branch 9
                (.unit false 5 4772420
                (.unit false 12 9003844
                (.unit true 19 9536261
                (.unit true 6 9990273
                (.unit true 10 10011074
                (.unit false 8 4776452
                (.unit true 20 9503233
                (.contra false 6349444))))))))
                (.unit true 8 9474177
                (.unit true 10 7148161
                (.contra false 5841412))))))))))))
        (.unit true 20 6119553
        (.branch 10
          (.branch 3
            (.unit false 13 8745795
            (.branch 14
              (.branch 6
                (.unit false 17 6910339
                (.unit true 15 7934914
                (.unit false 5 5304965
                (.unit false 7 10264963
                (.unit true 19 6914498
                (.contra false 6349444))))))
                (.branch 7
                  (.unit false 11 3711427
                  (.unit false 17 4497859
                  (.unit true 15 7934914
                  (.unit false 5 5304965
                  (.unit true 16 8475653
                  (.unit true 12 10011009
                  (.unit false 8 4243972
                  (.unit true 9 9265729
                  (.unit false 18 9016327
                  (.contra true 6890309))))))))))
                  (.unit true 15 9789889
                  (.unit false 5 5304965
                  (.unit true 8 2125953
                  (.unit true 12 9990273
                  (.unit false 16 4243972
                  (.unit true 11 8475653
                  (.contra false 8221379)))))))))
              (.unit true 15 7664513
              (.unit false 5 5304965
              (.branch 8
                (.branch 12
                  (.unit false 16 4243972
                  (.unit true 11 8475653
                  (.contra false 8221379)))
                  (.unit true 11 3723393
                  (.unit true 17 8183937
                  (.unit false 6 6910339
                  (.unit true 7 9990273
                  (.contra false 10269123))))))
                (.unit true 7 7954945
                (.unit true 9 7955009
                (.unit true 16 7955329
                (.unit false 18 9016327
                (.unit false 19 7172547
                (.unit true 6 6631809
                (.unit false 12 3182979
                (.unit false 17 6910339
                (.contra true 8183937))))))))))))))
            (.branch 19
              (.branch 14
                (.unit false 5 7701125
                (.unit false 6 6349444
                (.unit true 8 10772673
                (.unit false 9 8745860
                (.unit true 12 3182979
                (.unit false 16 4243972
                (.unit true 11 8475653
                (.contra false 9270020))))))))
                (.branch 15
                  (.unit false 5 5304965
                  (.branch 8
                    (.unit false 11 6107652
                    (.unit true 16 8475653
                    (.contra false 7172612)))
                    (.unit true 6 10772673
                    (.branch 13
                      (.unit false 9 7418692
                      (.branch 17
                        (.unit false 16 9781892
                        (.unit true 11 8475653
                        (.contra false 7943108)))
                        (.unit true 18 9016392
                        (.unit false 12 6365958
                        (.contra true 7672579)))))
                      (.unit true 7 7954945
                      (.unit true 9 7955009
                      (.unit true 16 7955329
                      (.unit false 18 9016327
                      (.unit true 11 6611651
                      (.contra false 7160516))))))))))
                  (.unit true 13 7664513
                  (.unit true 7 7426951
                  (.branch 17
                    (.unit false 9 7934788
                    (.unit false 6 6894406
                    (.unit true 12 3182979
                    (.unit false 5 9536261
                    (.unit true 8 10772673
                    (.unit false 16 4243972
                    (.contra true 7430529)))))))
                    (.unit true 16 4522113
                    (.unit true 12 8196994
                    (.unit false 8 4243972
                    (.unit false 5 9536261
                    (.unit true 6 10772673
                    (.contra false 5309060)))))))))))
              (.unit true 18 6643905
              (.unit true 5 10838209
              (.unit false 15 5304965
              (.branch 13
                (.unit false 8 6103685
                (.unit false 7 7959173
                (.unit true 14 7426951
                (.unit false 9 4772420
                (.unit true 6 2392193
                (.unit true 16 9474177
                (.contra false 5300868)))))))
                (.unit true 14 7664513
                (.unit true 17 7934914
                (.unit false 9 4776516
                (.unit true 11 6345410
                (.unit false 7 8491911
                (.unit true 6 9789889
                (.unit true 12 6353667
                (.contra false 9769669))))))))))))))
          (.unit true 11 8741569
          (.branch 19
            (.branch 8
              (.unit false 16 8487944
              (.unit false 15 6107652
              (.unit false 12 9270020
              (.unit true 6 7431169
              (.branch 17
                (.unit false 3 6910339
                (.unit true 13 7406401
                (.unit false 5 9274053
                (.unit true 7 3174722
                (.contra false 6894406)))))
                (.unit true 13 7934914
                (.unit true 14 4522113
                (.unit true 18 4788353
                (.unit false 7 8491911
                (.unit true 9 7148161
                (.unit true 5 7169089
                (.contra false 10015236))))))))))))
              (.branch 9
                (.branch 15
                  (.unit false 5 7438916
                  (.unit false 13 8504132
                  (.unit true 3 10527042
                  (.branch 16
                    (.unit false 7 7172547
                    (.unit true 6 2125953
                    (.unit false 12 3182979
                    (.unit false 17 6910339
                    (.contra true 10011074)))))
                    (.unit true 14 7955329
                    (.unit true 17 7169089
                    (.unit false 6 6910339
                    (.unit true 7 2125953
                    (.unit false 18 8491911
                    (.contra true 4760066))))))))))
                  (.branch 7
                    (.unit false 16 7160516
                    (.branch 6
                      (.branch 17
                        (.unit false 3 6910339
                        (.unit false 13 7934788
                        (.unit true 14 7664513
                        (.unit true 12 7406401
                        (.contra false 7697158)))))
                        (.unit true 14 4522113
                        (.unit false 18 8491911
                        (.contra true 4788353))))
                      (.unit true 5 7430529
                      (.unit false 12 9536261
                      (.contra true 7431169)))))
                    (.unit true 14 7426951
                    (.branch 18
                      (.unit false 3 8483715
                      (.unit true 5 2650434
                      (.contra false 10035780)))
                      (.unit true 17 6889985
                      (.unit false 13 7934788
                      (.unit true 6 9789889
                      (.unit false 3 6910339
                      (.contra true 7393923)))))))))
                (.unit true 7 2658433
                (.unit true 18 9216129
                (.unit false 14 8491911
                (.unit true 13 7955009
                (.unit false 12 9532100
                (.branch 6
                  (.unit false 5 7963333
                  (.unit true 17 8217221
                  (.contra false 6894406)))
                  (.unit true 3 3182979
                  (.unit true 16 4235778
                  (.contra false 7172547)))))))))))
            (.branch 12
              (.branch 16
                (.unit false 8 4243972
                (.unit false 7 8237764
                (.unit true 9 2658433
                (.unit false 15 8238020
                (.unit true 14 7426951
                (.unit false 3 8483587
                (.unit true 18 6643905
                (.unit true 5 10838209
                (.contra false 10035780)))))))))
                (.branch 3
                  (.branch 17
                    (.unit false 6 6910339
                    (.branch 8
                      (.unit false 15 8221379
                      (.unit true 5 7430529
                      (.unit true 7 7430593
                      (.unit false 14 3715523
                      (.unit true 13 7664513
                      (.unit false 9 7934788
                      (.unit true 18 8991361
                      (.contra false 7934725))))))))
                      (.unit true 14 4235778
                      (.unit true 18 4760066
                      (.unit false 7 8491911
                      (.unit true 5 2125953
                      (.unit true 9 2392193
                      (.contra false 7672579))))))))
                    (.unit true 18 5054593
                    (.branch 9
                      (.unit false 6 3182979
                      (.unit false 8 9007811
                      (.unit true 14 4235778
                      (.contra false 8483587))))
                      (.unit true 7 7148161
                      (.unit false 14 8491911
                      (.unit true 15 4522113
                      (.unit false 8 10269123
                      (.contra true 7680642))))))))
                  (.unit true 18 6643905
                  (.unit true 5 10838209
                  (.branch 14
                    (.unit false 7 8491911
                    (.unit false 9 10035780
                    (.unit true 17 7148161
                    (.unit false 6 9769669
                    (.contra true 9740481)))))
                    (.unit true 17 7147713
                    (.unit false 6 9769669
                    (.unit true 8 4235778
                    (.unit true 13 5046659
                    (.contra false 7938885))))))))))
              (.unit true 9 9003649
              (.unit true 14 6349570
              (.branch 18
                (.unit false 7 8491911
                (.unit true 5 9536261
                (.contra false 10035780)))
                (.unit true 6 6365958
                (.unit true 3 6643905
                (.contra false 8483395))))))))))))
      (.unit true 3 1060993
      (.branch 6
        (.branch 20
          (.unit false 17 6910339
          (.branch 9
            (.unit false 12 3182979
            (.branch 14
              (.unit false 11 8483395
              (.unit false 15 9794115
              (.unit true 13 7934914
              (.unit false 10 8745795
              (.unit true 21 8741569
              (.unit true 16 7409793
              (.unit false 19 5845379
              (.unit false 7 7959555
              (.unit true 5 9536261
              (.unit true 18 6893697
              (.contra false 7967299)))))))))))
              (.unit true 13 8183937
              (.unit false 10 8745795
              (.unit true 8 3719426
              (.unit true 16 4251906
              (.unit true 19 8708354
              (.unit false 11 8487944
              (.unit true 21 8741569
              (.contra false 5845379))))))))))
            (.unit true 13 7934788
            (.unit false 10 8745795
            (.branch 16
              (.branch 19
                (.unit false 21 5845379
                (.unit true 11 8741569
                (.contra false 7942531)))
                (.unit true 15 7418114
                (.unit true 7 6894146
                (.unit false 14 7959555
                (.unit true 5 7701125
                (.unit true 12 8708354
                (.unit false 18 8200579
                (.unit true 8 9016392
                (.contra false 8221187)))))))))
              (.unit true 18 7151745
              (.unit true 11 7123585
              (.unit true 7 7148161
              (.unit false 14 8491911
              (.unit true 15 4522113
              (.unit true 12 4251906
              (.contra false 8200579))))))))))))
          (.unit true 21 6119553
          (.branch 19
            (.branch 16
              (.unit false 13 5845379
              (.unit false 18 6644099
              (.unit false 5 7168387
              (.unit true 7 6635970
              (.branch 9
                (.unit false 12 3182979
                (.unit true 17 8201025
                (.unit false 10 8758279
                (.unit true 15 5304965
                (.unit true 11 3457153
                (.contra false 8475590))))))
                (.unit true 8 10260801
                (.unit false 11 8487944
                (.unit true 15 3985666
                (.unit false 14 7426951
                (.contra true 8995522))))))))))
              (.branch 18
                (.unit false 12 6365958
                (.unit true 8 4243972
                (.unit false 15 6377859
                (.unit true 11 7406337
                (.unit true 14 8192258
                (.contra false 9232771))))))
                (.unit true 14 5316866
                (.unit true 7 7160066
                (.unit false 15 7426951
                (.unit true 17 4788353
                (.unit false 10 9507459
                (.unit true 5 5304965
                (.unit false 12 9536261
                (.unit true 8 4243972
                (.contra false 7692803)))))))))))
            (.branch 18
              (.branch 15
                (.unit false 12 5579139
                (.unit false 7 7426435
                (.unit true 5 9536261
                (.branch 11
                  (.unit false 16 8475653
                  (.unit true 8 4243972
                  (.unit false 14 3715459
                  (.unit true 10 4251906
                  (.contra false 5550467)))))
                  (.unit true 13 8441985
                  (.unit true 8 8471297
                  (.unit false 16 10027523
                  (.contra true 8237764))))))))
                (.unit true 5 6373697
                (.branch 11
                  (.unit false 16 8475653
                  (.unit true 8 7172612
                  (.unit false 14 3715459
                  (.unit true 13 7664513
                  (.unit true 17 4522113
                  (.contra false 6890309))))))
                  (.unit true 8 6107652
                  (.branch 13
                    (.unit false 10 10015235
                    (.unit true 9 8958081
                    (.unit false 17 9016392
                    (.unit true 16 7409793
                    (.contra false 10027523)))))
                    (.unit true 17 7934914
                    (.unit false 9 9016392
                    (.contra true 3985666))))))))
              (.unit true 17 5320833
              (.unit true 5 6635649
              (.branch 11
                (.unit false 16 8475653
                (.unit true 14 5316866
                (.unit true 7 7160066
                (.unit false 15 7426951
                (.unit false 8 3715459
                (.contra true 7172612))))))
                (.branch 9
                  (.unit false 12 3182979
                  (.unit true 13 8441985
                  (.unit true 8 8471297
                  (.contra false 9265989))))
                  (.unit true 10 8958081
                  (.unit true 7 9482498
                  (.unit true 14 8995522
                  (.unit false 15 7426951
                  (.unit true 13 3985666
                  (.unit false 16 4247939
                  (.unit true 12 7406337
                  (.contra false 5837445))))))))))))))))
        (.unit true 8 2121986
        (.branch 5
          (.branch 20
            (.branch 15
              (.unit false 10 5304965
              (.unit false 18 7434755
              (.unit false 12 8221187
              (.unit true 19 6365958
              (.unit true 16 10273154
              (.unit false 11 8487944
              (.unit true 21 8741569
              (.contra false 7176707))))))))
              (.branch 13
                (.unit false 10 8745795
                (.branch 16
                  (.unit false 11 4239875
                  (.unit true 21 8741569
                  (.contra false 10027523)))
                  (.unit true 12 10273154
                  (.branch 17
                    (.unit false 18 7938885
                    (.branch 9
                      (.unit false 11 9007811
                      (.unit true 21 8741569
                      (.contra false 9265989)))
                      (.unit true 7 9016327
                      (.unit false 19 9536261
                      (.contra true 8991361)))))
                    (.unit true 14 4522113
                    (.unit true 18 4788353
                    (.unit true 11 7409793
                    (.unit false 7 8491911
                    (.unit true 21 7430593
                    (.contra false 6611651))))))))))
                (.unit true 14 7664513
                (.unit true 17 7934914
                (.branch 9
                  (.unit false 18 9016392
                  (.unit false 12 7672579
                  (.unit true 19 6365958
                  (.unit false 10 7701125
                  (.unit true 11 3457153
                  (.unit false 16 8487944
                  (.contra true 10273154)))))))
                  (.unit true 11 3985666
                  (.unit true 19 7418692
                  (.unit false 10 7701125
                  (.unit false 16 8487944
                  (.unit true 12 10273154
                  (.contra false 9269955)))))))))))
            (.unit true 21 6119553
            (.branch 16
              (.unit false 11 8475653
              (.unit false 13 10027523
              (.unit false 19 7176707
              (.unit true 12 8441985
              (.unit true 17 8467266
              (.unit false 10 7168645
              (.unit true 9 8958081
              (.unit false 14 7672579
              (.contra true 6349444)))))))))
              (.branch 10
                (.branch 18
                  (.unit false 13 10015235
                  (.branch 14
                    (.unit false 19 7701125
                    (.unit false 11 6611651
                    (.unit true 12 8441985
                    (.unit true 17 8467266
                    (.unit false 9 9016392
                    (.unit true 7 3453186
                    (.contra false 5837445)))))))
                    (.unit true 15 7664513
                    (.unit true 7 9757121
                    (.contra false 7414403)))))
                  (.unit true 14 5316866
                  (.unit false 19 7701125
                  (.unit true 12 6365958
                  (.unit true 17 5054593
                  (.unit true 7 7160066
                  (.contra false 5837445)))))))
                (.unit true 12 10273154
                (.unit true 14 5300868
                (.unit true 17 9781892
                (.unit false 9 7672579
                (.unit true 11 8958081
                (.unit false 19 5825219
                (.unit true 18 5321345
                (.contra false 6611651))))))))))))
          (.unit true 7 1859713
          (.unit true 10 10248321
          (.branch 18
            (.unit false 15 7414403
            (.branch 17
              (.unit false 9 9016392
              (.unit false 16 8754247
              (.unit true 21 7430529
              (.branch 11
                (.unit false 14 8491911
                (.unit true 13 7664513
                (.contra false 5558915)))
                (.unit true 13 3985666
                (.unit false 20 8745795
                (.contra true 10289473)))))))
              (.unit true 13 7934914
              (.unit false 20 8745795
              (.unit true 21 6119553
              (.unit true 19 6373697
              (.unit false 11 9265859
              (.unit true 16 7409793
              (.unit false 9 9016327
              (.contra true 7410370))))))))))
            (.branch 20
              (.unit false 13 8745795
              (.unit true 19 6631809
              (.branch 17
                (.unit false 14 5313155
                (.unit true 15 7664513
                (.unit false 16 9519747
                (.unit true 12 4784386
                (.unit true 11 7676162
                (.contra false 8221379))))))
                (.unit true 15 7934914
                (.unit true 9 7934788
                (.unit true 21 6906177
                (.unit false 14 7426951
                (.unit true 12 8183937
                (.contra false 6353667)))))))))
              (.unit true 21 6119553
              (.unit true 19 6635649
              (.branch 14
                (.unit false 15 7426951
                (.unit false 17 9507459
                (.unit true 16 4788353
                (.unit false 11 8487944
                (.unit true 12 10011009
                (.unit true 9 7410370
                (.contra false 9003779)))))))
                (.unit true 16 5316866
                (.unit false 11 8487944
                (.unit true 9 8995522
                (.unit false 12 9003779
                (.contra true 8208770))))))))))))))))))

theorem checkChordCertTree_fortyThree_ok :
    checkChordCertTree 43 [(1, true)] circulantFortyThreeCertTree = true := by
  decide +kernel

/-- **Complete $N = 43$ Circulant Exhaustion**: no circulant graph on $43$ vertices is
$(5, 5)$-Ramsey-free (proving that $R(5, 5) > 43$ cannot be witnessed by any circulant graph). -/
theorem no_ramseyFree_circulantByPred_fortyThree :
    ∀ p : ℕ → Bool, ¬ IsRamseyFree (circulantByPred 43 p) 5 5 :=
  no_ramseyFree_circulantByPred_of_tree 43 circulantFortyThreeCertTree
    checkChordCertTree_fortyThree_ok

theorem no_ramseyFree_circulantGraph_fortyThree :
    ∀ chords : List ℕ, ¬ IsRamseyFree (circulantGraph 43 chords) 5 5 := by
  intro chords
  rw [circulantGraph_eq_circulantByPred]
  exact no_ramseyFree_circulantByPred_fortyThree (fun d => chords.contains d)

/-- **Sharp Circulant Threshold Theorem for $(5, 5)$**:
$N = 41$ admits a $(5, 5)$-Ramsey-free circulant graph, whereas neither $N = 42$ nor $N = 43$
admits any $(5, 5)$-Ramsey-free circulant graph. -/
theorem circulant_five_five_sharp_threshold_fortyOne :
    (∃ chords : List ℕ, IsRamseyFree (circulantGraph 41 chords) 5 5) ∧
      (∀ chords : List ℕ, ¬ IsRamseyFree (circulantGraph 42 chords) 5 5) ∧
      (∀ chords : List ℕ, ¬ IsRamseyFree (circulantGraph 43 chords) 5 5) :=
  ⟨⟨circulantFortyOneChords, isRamseyFree_circulantFortyOne⟩,
   no_ramseyFree_circulantGraph_fortyTwo,
   no_ramseyFree_circulantGraph_fortyThree⟩

end TruthMines.DiagonalRamseyFiveFive
