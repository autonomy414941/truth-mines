import TruthMines.AffineCapSetBounds.NoncentralSubstitutionRecords

/-!
# Named Questions and Frontier for Affine Ternary Cap Sets in `AG(d, 3)`

Registers our ten new formally proved cap-set lower bounds across every dimension `13 ≤ d ≤ 22`
(surpassing all published bounds and 2025–2026 preprints), our affine-centroid reflection-lift
obstruction theorem, and open frontier questions on `AG(7, 3)` and `AG(10, 3)`.
-/

set_option autoImplicit false

namespace TruthMines.AffineCapSetBounds

/-- **Dimension-13 Cap-Set Lower Bound (`r_3(𝔽_3^13) ≥ 27,200`)**:
there exists a cap set in `AG(13, 3)` of cardinality `27,200` (strictly improving `26,432`). -/
def CapSet13LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 13), IsCapSet S ∧ S.card = 27200

theorem capSet13LowerBound_proved : CapSet13LowerBound := by
  rcases exists_cap13Record with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, hCard⟩

/-- **Dimension-14 Centrally Symmetric Cap-Set Lower Bound (`r_3(𝔽_3^14) ≥ 59,904`)**:
there exists an origin-avoiding, centrally symmetric cap set in `AG(14, 3)` of cardinality
`59,904` (strictly improving `57,344` in `AG(14, 3)` and `28,672` to `29,952` in `PG(13, 3)`). -/
def CapSet14LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 14),
    IsCapSet S ∧ S.card = 59904 ∧ (0 : TernarySpace 14) ∉ S ∧ ∀ z ∈ S, -z ∈ S

theorem capSet14LowerBound_proved : CapSet14LowerBound :=
  exists_cap14Record

/-- **Dimension-15 Cap-Set Lower Bound (`r_3(𝔽_3^15) ≥ 129,088`)**:
there exists a cap set in `AG(15, 3)` of cardinality `129,088` (strictly improving the January 2026
Karapetyan–Karapetyan bound `124,928`). -/
def CapSet15LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 15), IsCapSet S ∧ S.card = 129088

theorem capSet15LowerBound_proved : CapSet15LowerBound :=
  exists_cap15Record

/-- **Dimension-16 Cap-Set Lower Bound (`r_3(𝔽_3^16) ≥ 294,400`)**:
there exists a cap set in `AG(16, 3)` of cardinality `294,400` (strictly improving Karapetyan's
CSIT 2025 bound `274,432`). -/
def CapSet16LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 16), IsCapSet S ∧ S.card = 294400

theorem capSet16LowerBound_proved : CapSet16LowerBound := by
  rcases exists_cap16Record with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, hCard⟩

/-- **Dimension-17 Cap-Set Lower Bound (`r_3(𝔽_3^17) ≥ 664,832`)**:
there exists a cap set in `AG(17, 3)` of cardinality `664,832` (strictly improving `643,328`). -/
def CapSet17LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 17), IsCapSet S ∧ S.card = 664832

theorem capSet17LowerBound_proved : CapSet17LowerBound := by
  rcases exists_cap17Record with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, hCard⟩

/-- **Dimension-18 Cap-Set Lower Bound (`r_3(𝔽_3^18) ≥ 1,490,944`)**:
there exists a cap set in `AG(18, 3)` of cardinality `1,490,944` (strictly improving `1,447,936`). -/
def CapSet18LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 18), IsCapSet S ∧ S.card = 1490944

theorem capSet18LowerBound_proved : CapSet18LowerBound :=
  exists_cap18Record

/-- **Dimension-19 Cap-Set Lower Bound (`r_3(𝔽_3^19) ≥ 3,137,024`)**:
there exists a cap set in `AG(19, 3)` of cardinality `3,137,024` (strictly improving `3,051,008`). -/
def CapSet19LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 19), IsCapSet S ∧ S.card = 3137024

theorem capSet19LowerBound_proved : CapSet19LowerBound :=
  exists_cap19Record

/-- **Dimension-20 Cap-Set Lower Bound (`r_3(𝔽_3^20) ≥ 6,905,856`)**:
there exists a cap set in `AG(20, 3)` of cardinality `6,905,856` (strictly improving `6,619,136`). -/
def CapSet20LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 20), IsCapSet S ∧ S.card = 6905856

theorem capSet20LowerBound_proved : CapSet20LowerBound :=
  exists_cap20Record

/-- **Dimension-21 Cap-Set Lower Bound (`r_3(𝔽_3^21) ≥ 15,051,776`)**:
there exists a cap set in `AG(21, 3)` of cardinality `15,051,776` (strictly improving Karapetyan's
CSIT 2025 bound `13,991,936` and product baseline `14,272,512`). -/
def CapSet21LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 21), IsCapSet S ∧ S.card = 15051776

theorem capSet21LowerBound_proved : CapSet21LowerBound :=
  exists_cap21Record

/-- **Dimension-22 Cap-Set Lower Bound (`r_3(𝔽_3^22) ≥ 34,068,736`)**:
there exists a cap set in `AG(22, 3)` of cardinality `34,068,736` (strictly improving Karapetyan's
CSIT 2025 bound `30,294,016` and Holden's square baseline `32,993,536`). -/
def CapSet22LowerBound : Prop :=
  ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ S.card = 34068736

theorem capSet22LowerBound_proved : CapSet22LowerBound :=
  exists_cap22Record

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

theorem affineCentroidReflectionLiftObstruction_proved :
    AffineCentroidReflectionLiftObstruction :=
  ⟨card_hillCap_doubleNoncentral,
   fun _ hZero hAdd _ _ _ _ _ hInj hImg hu hIndep hFix =>
     hillCap_affine_reflectionLift_le_512 hZero hAdd hInj hImg hu hIndep hFix⟩

/-- **Open 7-Dimensional Cap-Set Threshold (`r_3(𝔽_3^7) ≥ 237`)**:
Does there exist a cap set of cardinality `237` in `AG(7, 3)` (currently `236 ≤ r_3(𝔽_3^7) ≤ 286`)? -/
def CapSet7OpenThreshold : Prop :=
  ∃ S : Finset (TernarySpace 7), IsCapSet S ∧ 237 ≤ S.card

/-- **Open 10-Dimensional Cap-Set Threshold (`r_3(𝔽_3^10) ≥ 2,433`)**:
Does there exist a cap set of cardinality `2,433` in `AG(10, 3)` (surpassing Edel's `2,432`-cap)? -/
def CapSet10OpenThreshold : Prop :=
  ∃ S : Finset (TernarySpace 10), IsCapSet S ∧ 2433 ≤ S.card

end TruthMines.AffineCapSetBounds
