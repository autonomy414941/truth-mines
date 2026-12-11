import TruthMines.DiagonalRamseyFiveFive.FoundationsAndSmallExactValues

/-!
# Exoo's Forty-Two-Vertex Lower Bound ($R(5, 5) \ge 43$) and Induced Non-Extendability Barrier

This module formalizes Geoffrey Exoo's 1989 breakthrough lower-bound construction
($R(5, 5) \ge 43$, *J. Graph Theory* **13**(1) (1989), 97–98) together with an unconditional
pure-kernel certificate refuting all $2^{42}$ one-vertex extensions:

1. **Exoo's Forty-Two-Vertex Graph (`exooFortyTwoGraph : SymGraph 42`)**:
   - Obtained from the cyclic coloring on $\mathbb{Z}_{43}$ with chord set
     $S_{43} = \{1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21\}$ by deleting vertex $0$
     (retaining labels $1, \dots, 42$) and flipping $16$ red edges to blue: $(11, 32)$ and
     $(j, j + 1)$ for $j \in \{4, 5, 6, 7, 13, 14, 15, 16, 23, 24, 30, 33, 39, 40, 41\}$.
   - `isRamseyFree_exooFortyTwoGraph`: pure-kernel verification that `exooFortyTwoGraph` contains
     neither a $5$-clique nor a $5$-independent set.
   - `fortyThree_le_ramseyNumber_five_five`: $43 \le R(5, 5)$.
2. **Induced Non-Extendability Barrier (`no_ramseyFree_contains_exooFortyTwoGraph`)**:
   - Every possible adjacency vector $f : \operatorname{Fin} 42 \to \operatorname{Bool}$ from an
     external vertex to `exooFortyTwoGraph` completes either one of its $1{,}148$ $4$-cliques to a
     $5$-clique or one of its $1{,}170$ $4$-independent sets to a $5$-independent set.
   - Certified in the pure kernel via a $129$-node unit-propagation decision tree (`ExtCertTree`
     with $19$ binary splits and $20$ monochromatic-$K_4$ contradiction leaves), proving that no
     $(5, 5)$-Ramsey-free simple graph on $n \ge 43$ vertices can contain `exooFortyTwoGraph` as an
     induced subgraph.
-/

set_option autoImplicit false

namespace TruthMines.DiagonalRamseyFiveFive

/-! ## Section A: Exoo's 1989 Forty-Two-Vertex $(5, 5)$-Ramsey-Free Graph -/

/-- Base cyclic chord list $S_{43} = \{1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21\}$ on $\mathbb{Z}_{43}$. -/
def exooBaseChords : List ℕ :=
  [1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21]

/-- Consecutive vertex labels $j \in \{1, \dots, 41\}$ whose edge $(j, j + 1)$ is flipped in Exoo's
modification of $C_{43}(S_{43}) \setminus \{0\}$. -/
def exooFlipConsecutive : List ℕ :=
  [4, 5, 6, 7, 13, 14, 15, 16, 23, 24, 30, 33, 39, 40, 41]

/-- Ordered pair `(min a b, max a b)` of natural numbers. -/
def exooPairOrder (a b : ℕ) : ℕ × ℕ :=
  if a ≤ b then (a, b) else (b, a)

theorem exooPairOrder_comm (a b : ℕ) : exooPairOrder a b = exooPairOrder b a := by
  unfold exooPairOrder
  by_cases hEq : a = b
  · subst hEq; simp
  · by_cases hLe : a ≤ b
    · have hNotLe : ¬ b ≤ a := by omega
      simp [hLe, hNotLe]
    · have hLe' : b ≤ a := by omega
      simp [hLe, hLe']

/-- Predicate identifying the $16$ flipped pairs among labels $1, \dots, 42$. -/
def exooIsFlippedPair (a b : ℕ) : Bool :=
  let p := exooPairOrder a b
  (p.1 == 11 && p.2 == 32) ||
    (p.2 == p.1 + 1 && exooFlipConsecutive.contains p.1)

/-- Adjacency predicate of Exoo's $42$-vertex graph on `Fin 42` (representing labels $1, \dots, 42$). -/
def exooFortyTwoAdj (u v : Fin 42) : Bool :=
  if u == v then false
  else
    let p := exooPairOrder (u.1 + 1) (v.1 + 1)
    let d := min (p.2 - p.1) (43 - (p.2 - p.1))
    let base := exooBaseChords.contains d
    if exooIsFlippedPair (u.1 + 1) (v.1 + 1) then !base else base

/-- **Exoo's Forty-Two-Vertex Graph (1989)** as a `SymGraph 42`. -/
def exooFortyTwoGraph : SymGraph 42 where
  adj := exooFortyTwoAdj
  symm u v := by
    unfold exooFortyTwoAdj exooIsFlippedPair
    by_cases h : u = v
    · subst h; simp
    · have huv : (u == v) = false := beq_eq_false_iff_ne.mpr h
      have hvu : (v == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [huv, hvu, exooPairOrder_comm (u.1 + 1) (v.1 + 1)]
  loopless u := by
    unfold exooFortyTwoAdj
    simp

/-- **Pure-Kernel Certification of Exoo's Graph**: `exooFortyTwoGraph` has neither a $5$-clique nor a
$5$-independent set. -/
theorem isRamseyFree_exooFortyTwoGraph : IsRamseyFree exooFortyTwoGraph 5 5 :=
  isRamseyFreeBool_sound (by decide +kernel)

/-- **Exoo's Lower Bound (1989)**: $43 \le R(5, 5)$. -/
theorem fortyThree_le_ramseyNumber_five_five : 43 ≤ ramseyNumber 5 5 :=
  gt_of_isRamseyFree isRamseyFree_exooFortyTwoGraph

/-! ## Section B: Pure-Kernel Certificate Refuting All $2^{42}$ One-Vertex Extensions -/

/-- Association-list lookup for partial Boolean assignments on natural-number keys. -/
def envLookup : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | (k, val) :: rest, u => if k == u then some val else envLookup rest u

/-- Consistency of a partial assignment `env` with a total adjacency vector `f : Fin 42 → Bool`. -/
def EnvAgrees (f : Fin 42 → Bool) (env : List (ℕ × Bool)) : Prop :=
  ∀ k val, envLookup env k = some val → ∃ hk : k < 42, f ⟨k, hk⟩ = val

theorem envAgrees_nil (f : Fin 42 → Bool) : EnvAgrees f [] := by
  intro k val h
  simp [envLookup] at h

theorem envAgrees_cons {f : Fin 42 → Bool} {env : List (ℕ × Bool)} {u : ℕ} {val : Bool}
    (hEnv : EnvAgrees f env) (hu : u < 42) (hfu : f ⟨u, hu⟩ = val) :
    EnvAgrees f ((u, val) :: env) := by
  intro k v hLook
  unfold envLookup at hLook
  by_cases hEq : u == k
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at hLook
    have huk : u = k := eq_of_beq hEq
    subst huk
    exact ⟨hu, hfu.trans hLook⟩
  · simp only [hEq] at hLook
    exact hEnv k v hLook

/-- Boolean check that four indices `xA, xB, xC, xD < 42` are pairwise distinct and form a
monochromatic $K_4$ of color `color` in `exooFortyTwoGraph`. -/
def isMonoQuadExoo (color : Bool) (xA xB xC xD : ℕ) : Bool :=
  if h : xA < 42 ∧ xB < 42 ∧ xC < 42 ∧ xD < 42 then
    (xA != xB) && (xA != xC) && (xA != xD) &&
    (xB != xC) && (xB != xD) && (xC != xD) &&
    let a : Fin 42 := ⟨xA, h.1⟩
    let b : Fin 42 := ⟨xB, h.2.1⟩
    let c : Fin 42 := ⟨xC, h.2.2.1⟩
    let d : Fin 42 := ⟨xD, h.2.2.2⟩
    (exooFortyTwoGraph.adj a b == color) &&
    (exooFortyTwoGraph.adj a c == color) &&
    (exooFortyTwoGraph.adj a d == color) &&
    (exooFortyTwoGraph.adj b c == color) &&
    (exooFortyTwoGraph.adj b d == color) &&
    (exooFortyTwoGraph.adj c d == color)
  else false

/-- Soundness of `isMonoQuadExoo`: extracts four pairwise distinct `Fin 42` vertices whose six
internal edges all equal `color` in `exooFortyTwoGraph`. -/
theorem isMonoQuadExoo_sound {color : Bool} {xA xB xC xD : ℕ}
    (h : isMonoQuadExoo color xA xB xC xD = true) :
    ∃ (hA : xA < 42) (hB : xB < 42) (hC : xC < 42) (hD : xD < 42),
      let a : Fin 42 := ⟨xA, hA⟩
      let b : Fin 42 := ⟨xB, hB⟩
      let c : Fin 42 := ⟨xC, hC⟩
      let d : Fin 42 := ⟨xD, hD⟩
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      exooFortyTwoGraph.adj a b = color ∧
      exooFortyTwoGraph.adj a c = color ∧
      exooFortyTwoGraph.adj a d = color ∧
      exooFortyTwoGraph.adj b c = color ∧
      exooFortyTwoGraph.adj b d = color ∧
      exooFortyTwoGraph.adj c d = color := by
  unfold isMonoQuadExoo at h
  split_ifs at h with hBounds
  rcases hBounds with ⟨hA, hB, hC, hD⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc] at h
  rcases h with ⟨hAB, hAC, hAD, hBC, hBD, hCD, eAB, eAC, eAD, eBC, eBD, eCD⟩
  refine ⟨hA, hB, hC, hD, ?_, ?_, ?_, ?_, ?_, ?_, eAB, eAC, eAD, eBC, eBD, eCD⟩
  · exact fun hEq => hAB (congrArg Fin.val hEq)
  · exact fun hEq => hAC (congrArg Fin.val hEq)
  · exact fun hEq => hAD (congrArg Fin.val hEq)
  · exact fun hEq => hBC (congrArg Fin.val hEq)
  · exact fun hEq => hBD (congrArg Fin.val hEq)
  · exact fun hEq => hCD (congrArg Fin.val hEq)

/-- Unit-propagation and binary-branching refutation tree for one-vertex extensions of
`exooFortyTwoGraph`. -/
inductive ExtCertTree where
  | contra (color : Bool) (xA xB xC xD : ℕ)
  | unit (color : Bool) (u xA xB xC : ℕ) (next : ExtCertTree)
  | branch (u : ℕ) (ifFalse ifTrue : ExtCertTree)

/-- Pure-kernel Boolean verifier for `ExtCertTree`. -/
def checkExtCertTree (env : List (ℕ × Bool)) : ExtCertTree → Bool
  | .contra color xA xB xC xD =>
      isMonoQuadExoo color xA xB xC xD &&
      (envLookup env xA == some color) &&
      (envLookup env xB == some color) &&
      (envLookup env xC == some color) &&
      (envLookup env xD == some color)
  | .unit color u xA xB xC next =>
      Nat.blt u 42 &&
      isMonoQuadExoo color u xA xB xC &&
      (envLookup env xA == some color) &&
      (envLookup env xB == some color) &&
      (envLookup env xC == some color) &&
      checkExtCertTree ((u, !color) :: env) next
  | .branch u ifFalse ifTrue =>
      Nat.blt u 42 &&
      checkExtCertTree ((u, false) :: env) ifFalse &&
      checkExtCertTree ((u, true) :: env) ifTrue

/-- If `f : Fin 42 → Bool` never assigns `color` simultaneously to all four vertices of a
monochromatic $K_4$ of color `color` in `exooFortyTwoGraph`, then any verified `ExtCertTree`
refutes `EnvAgrees f env`. -/
theorem checkExtCertTree_refutes
    (f : Fin 42 → Bool)
    (hNoQuad : ∀ (color : Bool) (a b c d : Fin 42),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      exooFortyTwoGraph.adj a b = color →
      exooFortyTwoGraph.adj a c = color →
      exooFortyTwoGraph.adj a d = color →
      exooFortyTwoGraph.adj b c = color →
      exooFortyTwoGraph.adj b d = color →
      exooFortyTwoGraph.adj c d = color →
      ¬ (f a = color ∧ f b = color ∧ f c = color ∧ f d = color)) :
    ∀ (tree : ExtCertTree) (env : List (ℕ × Bool)),
      checkExtCertTree env tree = true → EnvAgrees f env → False
  | .contra color xA xB xC xD, env, hCheck, hEnv => by
      unfold checkExtCertTree at hCheck
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hCheck
      rcases hCheck with ⟨hMono, lA, lB, lC, lD⟩
      obtain ⟨hA, hB, hC, hD, nAB, nAC, nAD, nBC, nBD, nCD, eAB, eAC, eAD, eBC, eBD, eCD⟩ :=
        isMonoQuadExoo_sound hMono
      obtain ⟨_, fA⟩ := hEnv xA color lA
      obtain ⟨_, fB⟩ := hEnv xB color lB
      obtain ⟨_, fC⟩ := hEnv xC color lC
      obtain ⟨_, fD⟩ := hEnv xD color lD
      exact hNoQuad color ⟨xA, hA⟩ ⟨xB, hB⟩ ⟨xC, hC⟩ ⟨xD, hD⟩
        nAB nAC nAD nBC nBD nCD eAB eAC eAD eBC eBD eCD ⟨fA, fB, fC, fD⟩
  | .unit color u xA xB xC next, env, hCheck, hEnv => by
      unfold checkExtCertTree at hCheck
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, and_assoc] at hCheck
      rcases hCheck with ⟨hu, hMono, lA, lB, lC, hNext⟩
      obtain ⟨_, hA, hB, hC, nUA, nUB, nUC, nAB, nAC, nBC, eUA, eUB, eUC, eAB, eAC, eBC⟩ :=
        isMonoQuadExoo_sound hMono
      obtain ⟨_, fA⟩ := hEnv xA color lA
      obtain ⟨_, fB⟩ := hEnv xB color lB
      obtain ⟨_, fC⟩ := hEnv xC color lC
      have hfuNot : f ⟨u, hu⟩ ≠ color := fun hfu =>
        hNoQuad color ⟨u, hu⟩ ⟨xA, hA⟩ ⟨xB, hB⟩ ⟨xC, hC⟩
          nUA nUB nUC nAB nAC nBC eUA eUB eUC eAB eAC eBC ⟨hfu, fA, fB, fC⟩
      have hfu : f ⟨u, hu⟩ = !color := by
        cases hVal : f ⟨u, hu⟩ <;> cases color <;> simp_all
      exact checkExtCertTree_refutes f hNoQuad next ((u, !color) :: env) hNext
        (envAgrees_cons hEnv hu hfu)
  | .branch u ifFalse ifTrue, env, hCheck, hEnv => by
      unfold checkExtCertTree at hCheck
      simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hCheck
      rcases hCheck with ⟨hu, hF, hT⟩
      cases hfu : f ⟨u, hu⟩
      · exact checkExtCertTree_refutes f hNoQuad ifFalse ((u, false) :: env) hF
          (envAgrees_cons hEnv hu hfu)
      · exact checkExtCertTree_refutes f hNoQuad ifTrue ((u, true) :: env) hT
          (envAgrees_cons hEnv hu hfu)

/-- Explicit $129$-node ($19$-split, $20$-leaf) refutation tree for all $2^{42}$ one-vertex
extensions of `exooFortyTwoGraph`. -/
def exooFortyTwoExtCert : ExtCertTree :=
  (.branch 21
    (.branch 32
      (.branch 4
        (.unit false 13 4 21 32
        (.unit false 15 4 21 32
        (.unit false 36 4 21 32
        (.unit false 38 4 21 32
        (.contra true 13 15 36 38)))))
        (.branch 6
          (.unit false 15 6 21 32
          (.unit false 17 6 21 32
          (.unit false 38 6 21 32
          (.unit false 40 6 21 32
          (.contra true 15 17 38 40)))))
          (.branch 24
            (.unit false 27 21 24 32
            (.unit true 29 4 6 27
            (.contra false 21 24 29 32)))
            (.unit true 22 4 6 24
            (.unit true 26 4 6 24
            (.unit true 31 4 6 24
            (.unit true 37 4 6 24
            (.contra false 22 26 31 37))))))))
      (.branch 30
        (.branch 2
          (.unit false 6 2 21 30
          (.unit false 13 2 21 30
          (.unit false 26 2 21 30
          (.unit false 36 2 21 30
          (.contra true 6 13 26 36)))))
          (.branch 25
            (.unit false 6 21 25 30
            (.unit false 29 21 25 30
            (.unit false 36 21 25 30
            (.unit true 13 6 29 36
            (.unit false 4 13 21 30
            (.unit true 16 2 4 29
            (.unit true 22 2 4 29
            (.unit true 31 2 4 29
            (.contra false 16 22 25 31)))))))))
            (.unit true 3 2 25 32
            (.unit true 9 2 25 32
            (.unit true 12 2 25 32
            (.unit true 18 2 25 32
            (.contra false 3 9 12 18)))))))
        (.branch 18
          (.branch 12
            (.unit false 13 12 18 21
            (.unit false 15 12 18 21
            (.unit false 27 12 18 21
            (.unit false 29 12 18 21
            (.contra true 13 15 27 29)))))
            (.unit true 10 12 30 32
            (.unit false 13 10 18 21
            (.unit false 15 10 18 21
            (.unit false 27 10 18 21
            (.unit false 29 10 18 21
            (.contra true 13 15 27 29)))))))
          (.unit true 5 18 30 32
          (.unit true 16 18 30 32
          (.unit true 20 18 30 32
          (.unit false 1 5 16 20
          (.unit true 3 1 30 32
          (.unit true 14 1 30 32
          (.unit true 31 1 30 32
          (.contra false 3 14 20 31)))))))))))
    (.branch 41
      (.branch 7
        (.branch 1
          (.unit false 4 1 7 41
          (.unit false 6 1 7 41
          (.unit false 33 1 7 41
          (.unit false 35 1 7 41
          (.contra true 4 6 33 35)))))
          (.branch 3
            (.unit false 4 3 7 41
            (.unit false 6 3 7 41
            (.unit false 22 3 7 41
            (.unit true 0 1 21 22
            (.unit true 8 1 21 22
            (.unit false 11 0 3 8
            (.unit true 31 1 11 21
            (.unit false 35 3 7 31
            (.contra true 4 6 22 35)))))))))
            (.unit true 19 1 3 21
            (.unit true 23 1 3 21
            (.unit true 28 1 3 21
            (.unit true 34 1 3 21
            (.contra false 19 23 28 34)))))))
        (.branch 9
          (.branch 37
            (.unit false 3 9 37 41
            (.unit false 13 9 37 41
            (.unit false 26 9 37 41
            (.unit true 1 3 13 26
            (.unit false 33 1 9 41
            (.contra true 3 13 26 33))))))
            (.unit true 8 7 21 37
            (.unit true 14 7 21 37
            (.unit true 19 7 21 37
            (.unit true 23 7 21 37
            (.contra false 8 14 19 23))))))
          (.unit true 8 7 9 21
          (.unit true 19 7 9 21
          (.unit true 23 7 9 21
          (.unit true 34 7 9 21
          (.contra false 8 19 23 34)))))))
      (.branch 34
        (.branch 0
          (.branch 39
            (.unit false 15 0 34 39
            (.unit false 28 0 34 39
            (.unit false 38 0 34 39
            (.unit false 40 0 34 39
            (.contra true 15 28 38 40)))))
            (.unit true 8 21 39 41
            (.unit false 19 0 8 34
            (.contra true 19 21 39 41))))
          (.unit true 14 0 21 41
          (.unit true 20 0 21 41
          (.unit true 23 0 21 41
          (.unit true 31 0 21 41
          (.contra false 14 20 23 31))))))
        (.unit true 5 21 34 41
        (.unit true 11 21 34 41
        (.unit true 14 21 34 41
        (.unit false 8 5 11 14
        (.unit false 20 5 11 14
        (.contra true 8 20 21 41)))))))))

theorem checkExtCertTree_exooFortyTwoExtCert :
    checkExtCertTree [] exooFortyTwoExtCert = true := by
  decide +kernel

/-- Helper building a $5$-element `Finset` from five pairwise distinct vertices and checking
monochromatic adjacency of color `color`. -/
theorem hasMonoFive_of_quad_and_top {n : ℕ} (G : SymGraph n) (emb : Fin 42 ↪ Fin n)
    (hInd : G.induce emb = exooFortyTwoGraph)
    (top : Fin n) (hOut : ∀ u : Fin 42, emb u ≠ top)
    (color : Bool) (a b c d : Fin 42)
    (nAB : a ≠ b) (nAC : a ≠ c) (nAD : a ≠ d) (nBC : b ≠ c) (nBD : b ≠ d) (nCD : c ≠ d)
    (eAB : exooFortyTwoGraph.adj a b = color)
    (eAC : exooFortyTwoGraph.adj a c = color)
    (eAD : exooFortyTwoGraph.adj a d = color)
    (eBC : exooFortyTwoGraph.adj b c = color)
    (eBD : exooFortyTwoGraph.adj b d = color)
    (eCD : exooFortyTwoGraph.adj c d = color)
    (fA : G.adj top (emb a) = color)
    (fB : G.adj top (emb b) = color)
    (fC : G.adj top (emb c) = color)
    (fD : G.adj top (emb d) = color) :
    ¬ IsRamseyFree G 5 5 := by
  let S : Finset (Fin n) := {top, emb a, emb b, emb c, emb d}
  have hTopNot : top ∉ ({emb a, emb b, emb c, emb d} : Finset (Fin n)) := by
    simp [Ne.symm (hOut a), Ne.symm (hOut b), Ne.symm (hOut c), Ne.symm (hOut d)]
  have hANot : emb a ∉ ({emb b, emb c, emb d} : Finset (Fin n)) := by
    simp [emb.injective.ne nAB, emb.injective.ne nAC, emb.injective.ne nAD]
  have hBNot : emb b ∉ ({emb c, emb d} : Finset (Fin n)) := by
    simp [emb.injective.ne nBC, emb.injective.ne nBD]
  have hCNot : emb c ∉ ({emb d} : Finset (Fin n)) := by
    simp [emb.injective.ne nCD]
  have hCard : S.card = 5 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hTopNot,
        Finset.card_insert_of_notMem hANot,
        Finset.card_insert_of_notMem hBNot,
        Finset.card_insert_of_notMem hCNot,
        Finset.card_singleton]
  have hIndAdj : ∀ u v : Fin 42, G.adj (emb u) (emb v) = exooFortyTwoGraph.adj u v := by
    intro u v
    exact congrArg (fun H => H.adj u v) hInd
  have hAll : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.adj x y = color := by
    intro x hx y hy hNe
    dsimp [S] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hNe
    · exact fA
    · exact fB
    · exact fC
    · exact fD
    · rw [G.symm]; exact fA
    · exact absurd rfl hNe
    · rw [hIndAdj]; exact eAB
    · rw [hIndAdj]; exact eAC
    · rw [hIndAdj]; exact eAD
    · rw [G.symm]; exact fB
    · rw [hIndAdj, exooFortyTwoGraph.symm]; exact eAB
    · exact absurd rfl hNe
    · rw [hIndAdj]; exact eBC
    · rw [hIndAdj]; exact eBD
    · rw [G.symm]; exact fC
    · rw [hIndAdj, exooFortyTwoGraph.symm]; exact eAC
    · rw [hIndAdj, exooFortyTwoGraph.symm]; exact eBC
    · exact absurd rfl hNe
    · rw [hIndAdj]; exact eCD
    · rw [G.symm]; exact fD
    · rw [hIndAdj, exooFortyTwoGraph.symm]; exact eAD
    · rw [hIndAdj, exooFortyTwoGraph.symm]; exact eBD
    · rw [hIndAdj, exooFortyTwoGraph.symm]; exact eCD
    · exact absurd rfl hNe
  intro hFree
  cases color
  · apply hFree.2
    rw [hasIndep_iff]
    exact ⟨S, hCard, hAll⟩
  · apply hFree.1
    exact ⟨S, hCard, hAll⟩

/-- **Induced Non-Extendability Theorem for Exoo's $42$-Vertex Graph**:
No $(5, 5)$-Ramsey-free simple graph on $n \ge 43$ vertices can contain `exooFortyTwoGraph` as an
induced subgraph. -/
theorem no_ramseyFree_contains_exooFortyTwoGraph {n : ℕ} (hn : 43 ≤ n)
    (G : SymGraph n) (emb : Fin 42 ↪ Fin n)
    (hInd : G.induce emb = exooFortyTwoGraph) :
    ¬ IsRamseyFree G 5 5 := by
  intro hFree
  let img : Finset (Fin n) := Finset.univ.map emb
  have hCardLt : img.card < (Finset.univ : Finset (Fin n)).card := by
    simp only [img, Finset.card_map, Finset.card_fin]
    omega
  have hSdiffPos : 0 < (Finset.univ \ img).card := by
    have hSub : img ⊆ Finset.univ := Finset.subset_univ img
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub]
    omega
  obtain ⟨top, hTopMem⟩ := Finset.card_pos.mp hSdiffPos
  rw [Finset.mem_sdiff] at hTopMem
  have hOut : ∀ u : Fin 42, emb u ≠ top := by
    intro u hEq
    apply hTopMem.2
    rw [Finset.mem_map]
    exact ⟨u, Finset.mem_univ u, hEq⟩
  let f : Fin 42 → Bool := fun u => G.adj top (emb u)
  have hNoQuad : ∀ (color : Bool) (a b c d : Fin 42),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      exooFortyTwoGraph.adj a b = color →
      exooFortyTwoGraph.adj a c = color →
      exooFortyTwoGraph.adj a d = color →
      exooFortyTwoGraph.adj b c = color →
      exooFortyTwoGraph.adj b d = color →
      exooFortyTwoGraph.adj c d = color →
      ¬ (f a = color ∧ f b = color ∧ f c = color ∧ f d = color) := by
    intro color a b c d nAB nAC nAD nBC nBD nCD eAB eAC eAD eBC eBD eCD ⟨fA, fB, fC, fD⟩
    exact hasMonoFive_of_quad_and_top G emb hInd top hOut color a b c d
      nAB nAC nAD nBC nBD nCD eAB eAC eAD eBC eBD eCD fA fB fC fD hFree
  exact checkExtCertTree_refutes f hNoQuad exooFortyTwoExtCert []
    checkExtCertTree_exooFortyTwoExtCert (envAgrees_nil f)

/-- Specialization to $43$-vertex graphs extending `exooFortyTwoGraph` on the standard prefix
`Fin.castSuccEmb : Fin 42 ↪ Fin 43`. -/
theorem no_oneVertex_extension_of_exooFortyTwoGraph (G : SymGraph 43)
    (hExt : G.induce Fin.castSuccEmb = exooFortyTwoGraph) :
    ¬ IsRamseyFree G 5 5 :=
  no_ramseyFree_contains_exooFortyTwoGraph (le_refl 43) G Fin.castSuccEmb hExt

end TruthMines.DiagonalRamseyFiveFive
