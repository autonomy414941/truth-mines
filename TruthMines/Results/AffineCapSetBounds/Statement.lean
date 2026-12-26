module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Statements for Affine Ternary Cap Sets in `AG(d, 3)` (`13 ≤ d ≤ 22`)

Declares the affine ternary cap-set vocabulary (`TernarySpace`, `IsCapSet`, `hillCap`,
`hillAlphaOne`, `hillAlphaTwo`, `dot6`, and supporting base-`3` encoding helpers) and the
eleven settled claims (`13 ≤ d ≤ 22` lower bounds and the Hill-cap reflection-lift obstruction).
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds

/-- The `d`-dimensional affine space `AG(d, 3) = (ZMod 3)^d`. -/
abbrev TernarySpace (d : ℕ) := Fin d → ZMod 3

/-- A finite subset `S ⊆ AG(d, 3)` is a **cap set** if every zero-sum triple in `S` is constant. -/
def IsCapSet {d : ℕ} (S : Finset (TernarySpace d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z = 0 → x = y ∧ y = z

/-- Extract the `i`-th base-`3` digit of `c : ℕ`. -/
def digit6 (c : ℕ) (i : Fin 6) : ℕ :=
  (c / (3 ^ i.val)) % 3

/-- Decode `c : Fin 729` to `TernarySpace 6`. -/
def decode6 (c : Fin 729) : TernarySpace 6 :=
  fun i => ((digit6 c.val i : ℕ) : ZMod 3)

/-- Pack six base-`3` digits into `ℕ`. -/
def pack6 (f : Fin 6 → ℕ) : ℕ :=
  f 0 + 3 * f 1 + 9 * f 2 + 27 * f 3 + 81 * f 4 + 243 * f 5

/-- Encode `x : TernarySpace 6` as `Fin 729`. -/
def encode6 (x : TernarySpace 6) : Fin 729 :=
  ⟨pack6 (fun i => (x i).val), by
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    have h4 := ZMod.val_lt (x 4)
    have h5 := ZMod.val_lt (x 5)
    dsimp [pack6]
    omega⟩

lemma encode6_decode6 (c : Fin 729) : encode6 (decode6 c) = c := by
  apply Fin.ext
  have hc : c.val < 729 := c.isLt
  dsimp [encode6, decode6, pack6, digit6]
  have hcast : ∀ n : ℕ, n < 3 → ((n : ZMod 3).val) = n := by
    intro n hn
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  repeat rw [hcast _ (Nat.mod_lt _ (by decide))]
  omega

lemma decode6_injective : Function.Injective decode6 :=
  Function.LeftInverse.injective encode6_decode6

/-- Two-digit base-`27` decomposition `(a, b) ↦ a + 27 * b` of `Fin 729`, keeping all list
traversals in Lean's pure kernel at depth `≤ 27` (far below `maxRecDepth = 512`). -/
def pairTo6 (a b : Fin 27) : Fin 729 :=
  ⟨a.val + 27 * b.val, by omega⟩

lemma pairTo6_injective {a₁ b₁ a₂ b₂ : Fin 27}
    (h : pairTo6 a₁ b₁ = pairTo6 a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv : a₁.val + 27 * b₁.val = a₂.val + 27 * b₂.val := congrArg Fin.val h
  have ha₁ := a₁.isLt; have ha₂ := a₂.isLt
  constructor <;> (apply Fin.ext; omega)

/-- Depth-`27` collector of `{c : Fin 729 | pred c = true}` without building a `729`-element list. -/
def collect6 (pred : Fin 729 → Bool) : List (Fin 729) :=
  (List.finRange 27).flatMap (fun b =>
    ((List.finRange 27).filter (fun a => pred (pairTo6 a b))).map (fun a => pairTo6 a b))

lemma nodup_collect6 (pred : Fin 729 → Bool) : (collect6 pred).Nodup := by
  unfold collect6
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro b _
    refine List.Nodup.map ?_ (List.Nodup.filter _ (List.nodup_finRange 27))
    intro a₁ a₂ hEq
    exact (pairTo6_injective hEq).1
  · refine (List.nodup_finRange 27).pairwise_of_forall_ne ?_
    intro b₁ _ b₂ _ hne c hc₁ hc₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hc₁ hc₂
    rcases hc₁ with ⟨a₁, _, rfl⟩
    rcases hc₂ with ⟨a₂, _, hEq⟩
    exact hne (pairTo6_injective hEq).2.symm

/-- Lift a Boolean predicate on `Fin 729` to a `Finset (TernarySpace 6)`. -/
def lift6 (pred : Fin 729 → Bool) : Finset (TernarySpace 6) :=
  (⟨↑(collect6 pred), nodup_collect6 pred⟩ : Finset (Fin 729)).map
    ⟨decode6, decode6_injective⟩

/-- Support bitmask `∑_{i : nz} 2^i` of `c : Fin 729`. -/
def supportMask6 (c : Fin 729) : ℕ :=
  (if digit6 c.val 0 != 0 then 1 else 0) +
  (if digit6 c.val 1 != 0 then 2 else 0) +
  (if digit6 c.val 2 != 0 then 4 else 0) +
  (if digit6 c.val 3 != 0 then 8 else 0) +
  (if digit6 c.val 4 != 0 then 16 else 0) +
  (if digit6 c.val 5 != 0 then 32 else 0)

/-- The `10` support masks of Hill's `2-(6, 3, 2)` design `D`:
`(0,1,2)=7, (0,1,3)=11, (0,2,4)=21, (0,3,5)=41, (0,4,5)=49,
 (1,2,5)=38, (1,3,4)=26, (1,4,5)=50, (2,3,4)=28, (2,3,5)=44`. -/
def predHillSparse (c : Fin 729) : Bool :=
  let m := supportMask6 c
  m == 7 || m == 11 || m == 21 || m == 41 || m == 49 ||
  m == 38 || m == 26 || m == 50 || m == 28 || m == 44

/-- Number of entries equal to `2` among the `6` digits of `c`. -/
def countTwos6 (c : Fin 729) : ℕ :=
  (if digit6 c.val 0 == 2 then 1 else 0) +
  (if digit6 c.val 1 == 2 then 1 else 0) +
  (if digit6 c.val 2 == 2 then 1 else 0) +
  (if digit6 c.val 3 == 2 then 1 else 0) +
  (if digit6 c.val 4 == 2 then 1 else 0) +
  (if digit6 c.val 5 == 2 then 1 else 0)

def predEvenCube (c : Fin 729) : Bool :=
  (supportMask6 c == 63) && (countTwos6 c % 2 == 0)

/-- Hill's `80`-point sparse set `P ⊆ AG(6, 3)`. -/
def hillSparseSet : Finset (TernarySpace 6) := lift6 predHillSparse

/-- Even-parity `32`-point half-cube `Q₁ ⊆ AG(6, 3)`. -/
def evenCubeSet : Finset (TernarySpace 6) := lift6 predEvenCube

/-- Hill's `112`-cap `H = P ∪ Q₁ ⊆ AG(6, 3)`. -/
def hillCap : Finset (TernarySpace 6) := hillSparseSet ∪ evenCubeSet

/-- Noncentral functional `α₁(x) = x 2 + x 3 + x 4 + 2 = 0` (`x₂ + x₃ + x₄ = 1`). -/
def hillAlphaOne (x : TernarySpace 6) : ZMod 3 :=
  x 2 + x 3 + x 4 + 2

/-- Second noncentral functional `α₂(x) = x 1 + x 4 + x 5 + 2 = 0` (`x₁ + x₄ + x₅ = 1`). -/
def hillAlphaTwo (x : TernarySpace 6) : ZMod 3 :=
  x 1 + x 4 + x 5 + 2

/-- Standard bilinear dot product on `TernarySpace 6`. -/
def dot6 (u x : TernarySpace 6) : ZMod 3 :=
  u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 + u 5 * x 5

/-- **Dimension-13 Cap-Set Lower Bound (`r_3(𝔽_3^13) ≥ 27,200`)**:
there exists a cap set in `AG(13, 3)` of cardinality `27,200` (strictly improving `26,432`). -/
def CapSet13LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 13), IsCapSet S ∧ S.card = 27200

/-- Claim asserting `CapSet13LowerBound`. -/
def Claim.capSet13LowerBound_proved : Prop :=
  CapSet13LowerBound

/-- **Dimension-14 Centrally Symmetric Cap-Set Lower Bound (`r_3(𝔽_3^14) ≥ 59,904`)**:
there exists an origin-avoiding, centrally symmetric cap set in `AG(14, 3)` of cardinality
`59,904` (strictly improving `57,344` in `AG(14, 3)` and `28,672` to `29,952` in `PG(13, 3)`). -/
def CapSet14LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 14),
    IsCapSet S ∧ S.card = 59904 ∧ (0 : TernarySpace 14) ∉ S ∧ ∀ z ∈ S, -z ∈ S

/-- Claim asserting `CapSet14LowerBound`. -/
def Claim.capSet14LowerBound_proved : Prop :=
  CapSet14LowerBound

/-- **Dimension-15 Cap-Set Lower Bound (`r_3(𝔽_3^15) ≥ 129,088`)**:
there exists a cap set in `AG(15, 3)` of cardinality `129,088` (strictly improving the January 2026
Karapetyan–Karapetyan bound `124,928`). -/
def CapSet15LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 15), IsCapSet S ∧ S.card = 129088

/-- Claim asserting `CapSet15LowerBound`. -/
def Claim.capSet15LowerBound_proved : Prop :=
  CapSet15LowerBound

/-- **Dimension-16 Cap-Set Lower Bound (`r_3(𝔽_3^16) ≥ 294,400`)**:
there exists a cap set in `AG(16, 3)` of cardinality `294,400` (strictly improving Karapetyan's
CSIT 2025 bound `274,432`). -/
def CapSet16LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 16), IsCapSet S ∧ S.card = 294400

/-- Claim asserting `CapSet16LowerBound`. -/
def Claim.capSet16LowerBound_proved : Prop :=
  CapSet16LowerBound

/-- **Dimension-17 Cap-Set Lower Bound (`r_3(𝔽_3^17) ≥ 664,832`)**:
there exists a cap set in `AG(17, 3)` of cardinality `664,832` (strictly improving `643,328`). -/
def CapSet17LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 17), IsCapSet S ∧ S.card = 664832

/-- Claim asserting `CapSet17LowerBound`. -/
def Claim.capSet17LowerBound_proved : Prop :=
  CapSet17LowerBound

/-- **Dimension-18 Cap-Set Lower Bound (`r_3(𝔽_3^18) ≥ 1,490,944`)**:
there exists a cap set in `AG(18, 3)` of cardinality `1,490,944` (strictly improving `1,447,936`). -/
def CapSet18LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 18), IsCapSet S ∧ S.card = 1490944

/-- Claim asserting `CapSet18LowerBound`. -/
def Claim.capSet18LowerBound_proved : Prop :=
  CapSet18LowerBound

/-- **Dimension-19 Cap-Set Lower Bound (`r_3(𝔽_3^19) ≥ 3,137,024`)**:
there exists a cap set in `AG(19, 3)` of cardinality `3,137,024` (strictly improving `3,051,008`). -/
def CapSet19LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 19), IsCapSet S ∧ S.card = 3137024

/-- Claim asserting `CapSet19LowerBound`. -/
def Claim.capSet19LowerBound_proved : Prop :=
  CapSet19LowerBound

/-- **Dimension-20 Cap-Set Lower Bound (`r_3(𝔽_3^20) ≥ 6,905,856`)**:
there exists a cap set in `AG(20, 3)` of cardinality `6,905,856` (strictly improving `6,619,136`). -/
def CapSet20LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 20), IsCapSet S ∧ S.card = 6905856

/-- Claim asserting `CapSet20LowerBound`. -/
def Claim.capSet20LowerBound_proved : Prop :=
  CapSet20LowerBound

/-- **Dimension-21 Cap-Set Lower Bound (`r_3(𝔽_3^21) ≥ 15,051,776`)**:
there exists a cap set in `AG(21, 3)` of cardinality `15,051,776` (strictly improving Karapetyan's
CSIT 2025 bound `13,991,936` and product baseline `14,272,512`). -/
def CapSet21LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 21), IsCapSet S ∧ S.card = 15051776

/-- Claim asserting `CapSet21LowerBound`. -/
def Claim.capSet21LowerBound_proved : Prop :=
  CapSet21LowerBound

/-- **Dimension-22 Cap-Set Lower Bound (`r_3(𝔽_3^22) ≥ 34,068,736`)**:
there exists a cap set in `AG(22, 3)` of cardinality `34,068,736` (strictly improving Karapetyan's
CSIT 2025 bound `30,294,016` and Holden's square baseline `32,993,536`). -/
def CapSet22LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ S.card = 34068736

/-- Claim asserting `CapSet22LowerBound`. -/
def Claim.capSet22LowerBound_proved : Prop :=
  CapSet22LowerBound

/-- **Affine-Centroid Reflection-Lift Obstruction on Hill's `112`-Cap**:
although `hillCap` admits an `18`-point noncentral affine codimension-`2` section, every affine
bijection `g(x) = L x + b` preserving `hillCap` fixes the origin (`b = 0`), forcing any
codimension-`2` flat containing `Fix(g)` to pass through `0` (`≤ 16` points) and bounding the
reflection-lift size `4 * (|hillCap| + |hillCap ∩ Fix(g)|)` by `512 < 520`. -/
def AffineCentroidReflectionLiftObstruction : Prop :=
  (hillCap.filter (fun x => hillAlphaOne x = 0 ∧ hillAlphaTwo x = 0)).card = 18 ∧
  ∀ (L : TernarySpace 6 → TernarySpace 6),
    L 0 = 0 → (∀ x y, L (x + y) = L x + L y) →
    ∀ (b u v : TernarySpace 6) (d₁ d₂ : ZMod 3),
      Set.InjOn (fun x => L x + b) hillCap →
      hillCap.image (fun x => L x + b) = hillCap →
      u ≠ 0 → (∀ c : ZMod 3, v ≠ fun i => c * u i) →
      (∀ x : TernarySpace 6, L x + b = x → dot6 u x = d₁ ∧ dot6 v x = d₂) →
      b = 0 ∧ 4 * (hillCap.card + (hillCap.filter (fun x => L x + b = x)).card) ≤ 512

/-- Claim asserting `AffineCentroidReflectionLiftObstruction`. -/
def Claim.affineCentroidReflectionLiftObstruction_proved : Prop :=
  AffineCentroidReflectionLiftObstruction

end TruthMines.Results.AffineCapSetBounds
