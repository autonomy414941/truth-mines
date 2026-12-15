import TruthMines.SmoothPoincare4D.WritheZeroEvaluationAndLassoBridge

/-!
# Planar Kauffman Projection Shadow Consistency and Over/Under Crossing-Sign Coupling

This module resolves **Early Draft Feedback #18 Risk 5** on Campaign Draft PR #386:

1. **Planar Projection Shadow Rotation & Genus-`0` Kauffman Consistency**:
   - In checkerboard Tait encoding `(D, overIsHead)`, the `0`-smoothing `D.basePerm` turns left from
     the over-strand to the under-strand at every crossing `i` (`overIsHead i = true` when the
     over-strand enters on head half-edges `{(dartA i, true), (dartB i, true)}`, and `false` when it
     enters on tail half-edges).
   - Consequently, the `4`-valent planar projection shadow around every vertex has half-edge cyclic
     rotation `planarShadowVertexRot D overIsHead : Equiv.Perm (Fin m × Bool)`, and its face
     permutation `planarShadowFaceStep D overIsHead := planarShadowVertexRot D overIsHead ∘ edgeFlip`
     decomposes `Fin m × Bool` into the two dual checkerboard region sets `smoothedPerm D (!overIsHead)`
     and `smoothedPerm D overIsHead`, with total region count
     `planarShadowFaceCount D overIsHead = smoothedCircleCount D (!overIsHead) + smoothedCircleCount D overIsHead`.
   - On a connected `n`-crossing projection shadow (`V - E + F = n - 2n + F = F - n`), genus-`0`
     planarity (`IsPlanarGenusZeroShadow D overIsHead`) holds iff `planarShadowFaceCount D overIsHead = n + 2`
     (Euler characteristic `2`).

2. **Rigidity of `overIsHead` on Connected Planar Shadows (Uncoupled Flip Breaks Planarity)**:
   - Exhaustively proves over all Boolean assignments `ov : Fin n → Bool` that `IsPlanarGenusZeroShadow D ov`
     holds **if and only if** `ov` equals the canonical checkerboard parity or its global `S²` mirror:
     - `hopfLinkDiagram` (`4` candidates): `ov = (fun _ => true) ∨ ov = (fun _ => false)`;
     - `hopfR2PokedLinkDiagram` (`16` candidates, non-alternating R2 bigon):
       `ov = hopfR2PokedOverIsHead ∨ ov = (fun i => !hopfR2PokedOverIsHead i)`;
     - `mazurLinkDiagram` (`128` candidates, `L7a6` / `7^2_1`):
       `ov = (fun _ => true) ∨ ov = (fun _ => false)` (whereas flipping a single crossing in `ov`
       alone drops `F` from `9` to `7`, genus `1`).
   - Certifies `GeometricDottedKirby12Diagram.HasPlanarKauffmanShadow` on all three geometric `(1, 2)`
     diagrams (`geometricHopfCancelling12Diagram`, `geometricHopfR2Poked12Diagram`,
     `geometricMazurWindingThree12Diagram`).

3. **Universal Planar Crossing Change (`D.flipCrossing i`) Coupling Over/Under Swap to Crossing Sign**:
   - Defines `D.flipCrossing i` (`basePerm := D.basePerm * Equiv.swap (D.dartA i) (D.dartB i)`),
     proving for **all** `n, m`, **all** `D : CheckerboardLinkDiagram n m`, **all**
     `O : StrandOrientation D`, **all** `ov : Fin n → Bool`, and **all** `i : Fin n`:
     1. `strandStep (D.flipCrossing i) = strandStep D` (so `O` and every `BijectiveStrandComponentColoring`
        lift canonically without changing any link strand traversal);
     2. `planarShadowVertexRot (D.flipCrossing i) (Function.update ov i (!ov i)) = planarShadowVertexRot D ov`
        (preserving the exact planar projection shadow and `IsPlanarGenusZeroShadow`);
     3. `(D.flipCrossing i, Function.update ov i (!ov i))` swaps which geometric strand passes over
        vs. under at crossing `i` while leaving all `j ≠ i` unchanged;
     4. **`(O.liftFlipCrossing i).derivedIsPositive i = !O.derivedIsPositive i`** while
        `(O.liftFlipCrossing i).derivedIsPositive j = O.derivedIsPositive j` for all `j ≠ i` —
        proving that any planar over/under crossing switch universally flips the geometric crossing
        sign `+1 ↔ -1`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Planar Projection Shadow Rotation and Genus-`0` Kauffman Consistency -/

/-- Dual checkerboard smoothing vertex `fun i => !ov i` associated to over-strand parity `ov`. -/
def dualShadowVertex {n : ℕ} (ov : Fin n → Bool) : CubeVertex n :=
  fun i => !ov i

/-- Cyclic half-edge rotation around the `4`-valent vertices (and `2`-valent subdivision points) of
the planar projection shadow determined by `(D, ov)`:
- `(x, false) ↦ (smoothedPerm D (!ov) x, true)`
- `(e, true) ↦ ((smoothedPerm D ov).symm e, false)`.
At any crossing `i = (a, b)`, when `ov i = true` this cycles the `4` incident half-edges as
`(a, false) → (P a, true) → (b, false) → (P b, true) → (a, false)`, and when `ov i = false` it
cycles them in the opposite planar crossing sense `(a, false) → (P b, true) → (b, false) → (P a, true)`. -/
def planarShadowVertexRot {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) : Equiv.Perm (Fin m × Bool) where
  toFun
    | (x, false) => (smoothedPerm D (dualShadowVertex ov) x, true)
    | (e, true) => ((smoothedPerm D ov).symm e, false)
  invFun
    | (x, false) => (smoothedPerm D ov x, true)
    | (e, true) => ((smoothedPerm D (dualShadowVertex ov)).symm e, false)
  left_inv := by
    rintro ⟨x, b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨x, b⟩
    cases b <;> simp

/-- Directed face-boundary walk permutation `planarShadowVertexRot D ov ∘ edgeFlip` on `Fin m × Bool`.
It preserves the Boolean sheet (`true` = black checkerboard faces walked by `smoothedPerm D (!ov)`,
`false` = white checkerboard faces walked by `(smoothedPerm D ov).symm`). -/
def planarShadowFaceStep {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) : Equiv.Perm (Fin m × Bool) where
  toFun p := planarShadowVertexRot D ov (edgeFlip p)
  invFun p := edgeFlip ((planarShadowVertexRot D ov).symm p)
  left_inv p := by dsimp; rw [Equiv.symm_apply_apply, edgeFlip_involutive]
  right_inv p := by dsimp; rw [edgeFlip_involutive, Equiv.apply_symm_apply]

@[simp] theorem planarShadowFaceStep_true {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) (d : Fin m) :
    planarShadowFaceStep D ov (d, true) = (smoothedPerm D (dualShadowVertex ov) d, true) := rfl

@[simp] theorem planarShadowFaceStep_false {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) (e : Fin m) :
    planarShadowFaceStep D ov (e, false) = ((smoothedPerm D ov).symm e, false) := rfl

/-- Total number of complementary planar regions (`F_black + F_white`) of the projection shadow
determined by `(D, ov)`. -/
def planarShadowFaceCount {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) : ℕ :=
  smoothedCircleCount D (dualShadowVertex ov) + smoothedCircleCount D ov

/-- Fast `List`/`Bool` evaluator for `planarShadowFaceCount D ov` (for `decide` on concrete diagrams). -/
def fastPlanarShadowFaceCount {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) : ℕ :=
  fastSmoothedCircleCount D (dualShadowVertex ov) + fastSmoothedCircleCount D ov

theorem planarShadowFaceCount_eq_fast {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) :
    planarShadowFaceCount D ov = fastPlanarShadowFaceCount D ov := by
  unfold planarShadowFaceCount fastPlanarShadowFaceCount
  rw [smoothedCircleCount_eq_filter_card, smoothedCircleCount_eq_filter_card]

/-- **Genus-`0` Planar Kauffman Shadow Consistency**:
for a connected `n`-crossing projection shadow (subdivided into `m` darts, which adds `(m - 2n)`
degree-`2` vertices and `(m - 2n)` edges without changing `V - E = -n`), Euler's formula on `S²`
(`V - E + F = 2`, genus `g = 0`) holds if and only if `planarShadowFaceCount D ov = n + 2`. -/
def IsPlanarGenusZeroShadow {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) : Prop :=
  planarShadowFaceCount D ov = n + 2

theorem isPlanarGenusZeroShadow_iff_fast {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) :
    IsPlanarGenusZeroShadow D ov ↔ fastPlanarShadowFaceCount D ov = n + 2 := by
  unfold IsPlanarGenusZeroShadow
  rw [planarShadowFaceCount_eq_fast]

/-! ## Section 2: Exhaustive Uniqueness of `overIsHead` on Hopf, R2-Poked Hopf, and Mazur (`L7a6`) -/

/-- On `hopfLinkDiagram` (`2` crossings), out of all `4` Boolean vectors `ov : Fin 2 → Bool`,
`IsPlanarGenusZeroShadow hopfLinkDiagram ov` (`F = 4`) holds **iff** `ov` is constant (`all true`
or `all false`). -/
theorem hopf_planarGenusZeroShadow_iff (ov : Fin 2 → Bool) :
    IsPlanarGenusZeroShadow hopfLinkDiagram ov ↔
      ov = (fun _ => true) ∨ ov = (fun _ => false) := by
  rw [isPlanarGenusZeroShadow_iff_fast]
  have h : ∀ w : Fin 2 → Bool,
      fastPlanarShadowFaceCount hopfLinkDiagram w = 4 ↔
        w = (fun _ => true) ∨ w = (fun _ => false) := by decide
  exact h ov

/-- On the non-alternating Reidemeister-II-poked Hopf diagram `hopfR2PokedLinkDiagram` (`4` crossings,
`8` darts), out of all `16` Boolean vectors `ov : Fin 4 → Bool`, `IsPlanarGenusZeroShadow` (`F = 6`)
holds **iff** `ov = hopfR2PokedOverIsHead` (`![true, true, true, false]`) or its global `S²` mirror
`![false, false, false, true]` (in particular, `fun _ => true` has `F = 4 ≠ 6`, genus `1`). -/
theorem hopfR2Poked_planarGenusZeroShadow_iff (ov : Fin 4 → Bool) :
    IsPlanarGenusZeroShadow hopfR2PokedLinkDiagram ov ↔
      ov = hopfR2PokedOverIsHead ∨ ov = (fun i => !hopfR2PokedOverIsHead i) := by
  rw [isPlanarGenusZeroShadow_iff_fast]
  have h : ∀ w : Fin 4 → Bool,
      fastPlanarShadowFaceCount hopfR2PokedLinkDiagram w = 6 ↔
        w = hopfR2PokedOverIsHead ∨ w = (fun i => !hopfR2PokedOverIsHead i) := by decide
  exact h ov

/-- On `mazurLinkDiagram` (`L7a6` / `7^2_1`, `7` crossings, `14` darts), out of all `128` Boolean
vectors `ov : Fin 7 → Bool`, `IsPlanarGenusZeroShadow` (`F = 9`) holds **iff** `ov` is constant
(`all true` or `all false`), whereas naively flipping `overIsHead` at any single crossing `i`
without updating `D.basePerm` drops `F` from `9` to `7` (non-planar genus `g = 1`). -/
theorem mazur_planarGenusZeroShadow_iff_and_singleFlip_obstruction :
    (∀ ov : Fin 7 → Bool,
      IsPlanarGenusZeroShadow mazurLinkDiagram ov ↔
        ov = (fun _ => true) ∨ ov = (fun _ => false)) ∧
    (∀ i : Fin 7,
      planarShadowFaceCount mazurLinkDiagram (Function.update (fun _ => true) i false) = 7 ∧
      ¬ IsPlanarGenusZeroShadow mazurLinkDiagram (Function.update (fun _ => true) i false)) := by
  simp only [isPlanarGenusZeroShadow_iff_fast, planarShadowFaceCount_eq_fast]
  refine ⟨fun ov => ?_, by decide⟩
  have hov : ov = ![ov 0, ov 1, ov 2, ov 3, ov 4, ov 5, ov 6] := by
    funext i; fin_cases i <;> rfl
  rw [hov]
  have hcheck : ∀ b0 b1 : Bool, ∀ w : Fin 5 → Bool,
      fastPlanarShadowFaceCount mazurLinkDiagram ![b0, b1, w 0, w 1, w 2, w 3, w 4] = 9 ↔
        ![b0, b1, w 0, w 1, w 2, w 3, w 4] = (fun _ => true) ∨
        ![b0, b1, w 0, w 1, w 2, w 3, w 4] = (fun _ => false) := by
    intro b0 b1
    cases b0 <;> cases b1 <;> decide
  exact hcheck (ov 0) (ov 1) ![ov 2, ov 3, ov 4, ov 5, ov 6]

/-- Planar Kauffman consistency certificate for a `GeometricDottedKirby12Diagram`. -/
def GeometricDottedKirby12Diagram.HasPlanarKauffmanShadow
    (K : GeometricDottedKirby12Diagram) : Prop :=
  IsPlanarGenusZeroShadow K.diagram K.overIsHead

/-- All three canonical geometric `(1, 2)` handlebody diagrams satisfy genus-`0` planar Kauffman
shadow consistency. -/
theorem canonicalGeometric12Diagrams_havePlanarKauffmanShadow (f : ℤ) :
    (geometricHopfCancelling12Diagram f).HasPlanarKauffmanShadow ∧
    (geometricHopfR2Poked12Diagram f).HasPlanarKauffmanShadow ∧
    (geometricMazurWindingThree12Diagram f).HasPlanarKauffmanShadow := by
  dsimp [GeometricDottedKirby12Diagram.HasPlanarKauffmanShadow,
    geometricHopfCancelling12Diagram, geometricHopfR2Poked12Diagram,
    geometricMazurWindingThree12Diagram]
  simp only [isPlanarGenusZeroShadow_iff_fast]
  exact ⟨by decide, by decide, by decide⟩

/-! ## Section 3: Universal Planar Crossing Change (`flipCrossing`) and Crossing-Sign Flip -/

/-- **Planar Over/Under Crossing Switch at Crossing `i` (`D.flipCrossing i`)**:
multiplies `D.basePerm` on the right by `Equiv.swap (D.dartA i) (D.dartB i)`, interchanging the
`0`-smoothing and `1`-smoothing at crossing `i` as required by checkerboard Tait convention when the
over-strand and under-strand at crossing `i` trade places in the plane. -/
def CheckerboardLinkDiagram.flipCrossing {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (i : Fin n) : CheckerboardLinkDiagram n m where
  basePerm := D.basePerm * Equiv.swap (D.dartA i) (D.dartB i)
  dartA := D.dartA
  dartB := D.dartB
  dart_ne := D.dart_ne
  disjoint_crossings := D.disjoint_crossings

private theorem ne_dartAB_of_crossingPartner_none {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (i : Fin n) {d : Fin m}
    (h : crossingPartner D d = none) : d ≠ D.dartA i ∧ d ≠ D.dartB i := by
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · subst hA; rw [crossingPartner_dartA] at h; cases h
  · subst hB; rw [crossingPartner_dartB] at h; cases h

private theorem ne_dartAB_of_crossingPartner_some {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (i : Fin n) {d d' : Fin m}
    (h : crossingPartner D d = some d') (hdA : d ≠ D.dartA i) (hdB : d ≠ D.dartB i) :
    d' ≠ D.dartA i ∧ d' ≠ D.dartB i := by
  have hsym := crossingPartner_symm D h
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · subst hA; rw [crossingPartner_dartA] at hsym; exact hdB (Option.some.inj hsym).symm
  · subst hB; rw [crossingPartner_dartB] at hsym; exact hdA (Option.some.inj hsym).symm

/-- **Universal Strand-Walk Invariance Under Crossing Change**:
switching over and under strands at crossing `i` via `D.flipCrossing i` leaves the directed
half-edge link-strand permutation `strandStep` **pointwise identical** on all `2m` half-edges. -/
theorem strandStep_flipCrossing_eq {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (i : Fin n) :
    strandStep (D.flipCrossing i) = strandStep D := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  cases b
  · rw [strandStep_false, strandStep_false]
    have hsymm : (D.flipCrossing i).basePerm.symm x =
        Equiv.swap (D.dartA i) (D.dartB i) (D.basePerm.symm x) := by
      apply (D.flipCrossing i).basePerm.injective
      simp [CheckerboardLinkDiagram.flipCrossing]
    have hcp : ∀ y, crossingPartner (D.flipCrossing i) y = crossingPartner D y := fun _ => rfl
    rw [hsymm, hcp]
    set d := D.basePerm.symm x
    by_cases hdA : d = D.dartA i
    · rw [hdA, Equiv.swap_apply_left, crossingPartner_dartB, crossingPartner_dartA]
      simp [CheckerboardLinkDiagram.flipCrossing]
    · by_cases hdB : d = D.dartB i
      · rw [hdB, Equiv.swap_apply_right, crossingPartner_dartA, crossingPartner_dartB]
        simp [CheckerboardLinkDiagram.flipCrossing]
      · rw [Equiv.swap_apply_of_ne_of_ne hdA hdB]
        cases hc : crossingPartner D d with
        | none => rfl
        | some d' =>
            obtain ⟨hd'A, hd'B⟩ := ne_dartAB_of_crossingPartner_some D i hc hdA hdB
            simp [CheckerboardLinkDiagram.flipCrossing, Equiv.swap_apply_of_ne_of_ne hd'A hd'B]
  · rw [strandStep_true, strandStep_true]
    have hcp : crossingPartner (D.flipCrossing i) x = crossingPartner D x := rfl
    rw [hcp]
    cases hc : crossingPartner D x with
    | some d' => rfl
    | none =>
        obtain ⟨hxA, hxB⟩ := ne_dartAB_of_crossingPartner_none D i hc
        simp [CheckerboardLinkDiagram.flipCrossing, Equiv.swap_apply_of_ne_of_ne hxA hxB]

/-- Canonical lift of any `StrandOrientation D` to `D.flipCrossing i` (preserving `O.orient`). -/
def StrandOrientation.liftFlipCrossing {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (i : Fin n) : StrandOrientation (D.flipCrossing i) where
  orient := O.orient
  orient_step p := by rw [strandStep_flipCrossing_eq]; exact O.orient_step p
  orient_flip := O.orient_flip

/-- **Universal Crossing-Sign Flip Under Planar Crossing Change (Feedback #18 Risk 5)**:
for *every* `CheckerboardLinkDiagram n m` `D`, *every* `O : StrandOrientation D`, and *every*
crossing `i : Fin n`, flipping crossing `i` negates `derivedIsPositive i` (`true ↔ false`) and
preserves `derivedIsPositive j` at all other crossings `j ≠ i`. -/
theorem derivedIsPositive_liftFlipCrossing {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (i : Fin n) :
    (O.liftFlipCrossing i).derivedIsPositive i = !O.derivedIsPositive i ∧
    (∀ j : Fin n, j ≠ i → (O.liftFlipCrossing i).derivedIsPositive j = O.derivedIsPositive j) := by
  constructor
  · unfold StrandOrientation.derivedIsPositive StrandOrientation.liftFlipCrossing
    dsimp [CheckerboardLinkDiagram.flipCrossing]
    rw [Equiv.swap_apply_left]
    have hstep : strandStep D (D.basePerm (D.dartA i), false) = (D.basePerm (D.dartB i), true) := by
      rw [strandStep_false, Equiv.symm_apply_apply, crossingPartner_dartA]
    have hor : O.orient (D.basePerm (D.dartB i), true) = !O.orient (D.basePerm (D.dartA i), true) := by
      rw [← hstep, O.orient_step]
      simpa [edgeFlip] using O.orient_flip (D.basePerm (D.dartA i), true)
    rw [hor]
    cases O.orient (D.dartA i, false) <;> cases O.orient (D.basePerm (D.dartA i), true) <;> rfl
  · intro j hji
    unfold StrandOrientation.derivedIsPositive StrandOrientation.liftFlipCrossing
    obtain ⟨h1, h2, _, _⟩ := D.disjoint_crossings hji
    dsimp [CheckerboardLinkDiagram.flipCrossing]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem swap_comm_crossingFactor_any {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) (i j : Fin n) :
    Equiv.swap (D.dartA i) (D.dartB i) * crossingFactor D v j =
      crossingFactor D v j * Equiv.swap (D.dartA i) (D.dartB i) := by
  by_cases hij : i = j
  · subst hij; unfold crossingFactor; split_ifs <;> simp
  · unfold crossingFactor
    split_ifs
    · obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings hij
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.mul_apply]
      by_cases ha : x = D.dartA i
      · subst ha
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_left]
      · by_cases hb : x = D.dartB i
        · subst hb
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4,
            Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
          by_cases hc : x = D.dartA j
          · subst hc
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
          · by_cases hd : x = D.dartB j
            · subst hd
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hc hd, Equiv.swap_apply_of_ne_of_ne ha hb]
    · simp

private theorem swap_comm_crossingFactor_listProd {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) (i : Fin n) :
    ∀ l : List (Fin n),
      Equiv.swap (D.dartA i) (D.dartB i) * (l.map (crossingFactor D v)).prod =
        (l.map (crossingFactor D v)).prod * Equiv.swap (D.dartA i) (D.dartB i)
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, swap_comm_crossingFactor_any D v i hd, mul_assoc,
        swap_comm_crossingFactor_listProd D v i tl, ← mul_assoc]

/-- **Universal Smoothing-Cube Duality of `flipCrossing`**:
`smoothedPerm (D.flipCrossing i) (Function.update v i (!v i)) = smoothedPerm D v` for every vertex `v`. -/
theorem smoothedPerm_flipCrossing_update {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (i : Fin n) (v : CubeVertex n) :
    smoothedPerm (D.flipCrossing i) (Function.update v i (!v i)) = smoothedPerm D v := by
  let u := Function.update v i (!v i)
  have hcf : (List.finRange n).map (crossingFactor (D.flipCrossing i) u) =
      (List.finRange n).map (crossingFactor D u) := rfl
  have hprod : smoothedPerm (D.flipCrossing i) u =
      smoothedPerm D u * Equiv.swap (D.dartA i) (D.dartB i) := by
    unfold smoothedPerm
    rw [hcf]; dsimp [CheckerboardLinkDiagram.flipCrossing]
    rw [mul_assoc, swap_comm_crossingFactor_listProd D u i, ← mul_assoc]
  rw [hprod]
  cases hvi : v i
  · have hui : u i = true := by simp [u, hvi]
    have huv : Function.update u i false = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hvi]
      · simp [u, Function.update, hj]
    rw [smoothedPerm_step D u i hui, huv, mul_assoc]
    have hsq : Equiv.swap (D.dartA i) (D.dartB i) * Equiv.swap (D.dartA i) (D.dartB i) = 1 := by
      apply Equiv.ext; intro x; simp
    rw [hsq, mul_one]
  · have huv : u = Function.update v i false := by
      funext j; by_cases hj : j = i <;> simp [u, Function.update, hj, hvi]
    rw [huv, ← smoothedPerm_step D v i hvi]

/-- **Universal Planar Shadow & Genus-`0` Invariance Under Coupled Crossing Change
`(D, ov) ↦ (D.flipCrossing i, Function.update ov i (!ov i))` (Feedback #18 Risk 5)**:
simultaneously flipping `D.flipCrossing i` and `ov i ↦ !ov i` leaves the planar projection shadow
rotation `planarShadowVertexRot`, the region count `planarShadowFaceCount`, and genus-`0` planarity
`IsPlanarGenusZeroShadow` **identically invariant** while flipping `derivedIsPositive i`! -/
theorem planarShadow_flipCrossing_invariance {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (ov : Fin n → Bool) (i : Fin n) :
    let ov' := Function.update ov i (!ov i)
    planarShadowVertexRot (D.flipCrossing i) ov' = planarShadowVertexRot D ov ∧
    planarShadowFaceCount (D.flipCrossing i) ov' = planarShadowFaceCount D ov ∧
    (IsPlanarGenusZeroShadow (D.flipCrossing i) ov' ↔ IsPlanarGenusZeroShadow D ov) := by
  intro ov'
  have hdual : dualShadowVertex ov' = Function.update (dualShadowVertex ov) i (!(dualShadowVertex ov i)) := by
    funext j; by_cases hj : j = i
    · subst hj; simp [ov', dualShadowVertex]
    · simp [ov', dualShadowVertex, Function.update, hj]
  have hs0 : smoothedPerm (D.flipCrossing i) (dualShadowVertex ov') =
      smoothedPerm D (dualShadowVertex ov) := by
    rw [hdual]; exact smoothedPerm_flipCrossing_update D i (dualShadowVertex ov)
  have hs1 : smoothedPerm (D.flipCrossing i) ov' = smoothedPerm D ov :=
    smoothedPerm_flipCrossing_update D i ov
  have hrot : planarShadowVertexRot (D.flipCrossing i) ov' = planarShadowVertexRot D ov := by
    apply Equiv.ext; rintro ⟨x, b⟩; cases b <;> simp [planarShadowVertexRot, hs0, hs1]
  have hfc : planarShadowFaceCount (D.flipCrossing i) ov' = planarShadowFaceCount D ov := by
    unfold planarShadowFaceCount smoothedCircleCount
    rw [hs0, hs1]
  exact ⟨hrot, hfc, by unfold IsPlanarGenusZeroShadow; rw [hfc]⟩

end TruthMines.SmoothPoincare4D
