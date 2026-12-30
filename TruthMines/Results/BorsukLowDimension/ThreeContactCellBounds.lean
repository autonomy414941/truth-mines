module

public import TruthMines.Results.BorsukLowDimension.ThreeContactAdaptiveFrames
public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCert

/-!
# Universal first-plane cell bounds and second-plane chord-span obstructions

Although no single contact or pair of contacts suffices for
`ThreeContactAdaptiveFrames.Statement` (`FixedContactFrameBlocker`,
`TwoContactFrameBlocker`), every individual frame `(k, θ)` imposes a strict
first-plane diameter bound on all five closed cells over the entire unaugmented
four-ball intersection `H₃(1/3)` (`‖x‖² ≤ 1/3` and `dist x uᵢ ≤ 1` for `i = 0, 1, 2`):

1. Because the three contacts `uᵢ = contact false i` have zero second-plane
   coordinates, the scaled frame map `frameCoords k θ` sends every `x ∈ H₃(1/3)`
   into the fixed four-ball intersection `InBalls` independently of both `k` and `θ`,
   while preserving first-plane Euclidean squared distance as
   `((z₀ - w₀)² + 3 (z₁ - w₁)²) / 12 = (x₀ - y₀)² + (x₁ - y₁)²`.
2. Three compact `SimplePolytopeCert` certificates (`25`, `69`, and `33` simple
   rational vertices for cells `0`, `2`, and `4`, extended to cells `1` and `3`
   by coordinate reflections) verify via pure kernel `decide` that for every
   frame `(k, θ)` and every `x, y ∈ H₃(1/3)` in a common closed cell `cell k θ j`:
   - `(x 0 - y 0)² + (x 1 - y 1)² ≤ 14 / 25` (`= 0.56`) when `j ∈ {0, 1, 4}`;
   - `(x 0 - y 0)² + (x 1 - y 1)² ≤ 179 / 200` (`= 0.895`) for all `j : Fin 5`.
3. Consequently, every blocking unit chord `(p, q)` of frame `(k, θ)` in `H₃(1/3)`
   must achieve second-plane squared span `(p 2 - q 2)² + (p 3 - q 3)² ≥ 21 / 200`
   (and `≥ 11 / 25` in cells `0, 1, 4`).
4. As an immediate corollary (`frameSplits_of_secondPlane_diam_sq_lt`), every subset
   `K ⊆ H₃(1/3)` (and hence every admissible body) whose second-plane projection
   has squared diameter `< 21 / 200` around *any* centre in `ℝ²` — requiring no
   origin-centring hypothesis — is split by *every* frame `(k, θ)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactCellBounds

open ThreeContactAdaptiveFrames
open DoubleTriangleSectors (contact)
open SimplePolytopeCert
open TruthMines.Core.Geometry.QuaternionRotation (mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Unaugmented four-ball region `H₃(1/3)`: the origin ball of squared radius `1/3`
intersected with the three unit balls around the first-plane equilateral contacts. -/
def InEquilateralHull (x : E) : Prop :=
  ‖x‖ ^ 2 ≤ 1 / 3 ∧ ∀ i : Fin 3, dist x (contact false i) ≤ 1

theorem admissible_subset_inEquilateralHull {K : Set E} (hK : Admissible K) :
    ∀ x ∈ K, InEquilateralHull x := by
  intro x hx
  exact ⟨hK.2.2.1 x hx, fun i => hK.2.2.2.2 x hx (contact false i) (hK.2.2.2.1 i)⟩

/-! ## Scaled four-ball intersection and pure-kernel simple-polytope certificates -/

private def site : Fin 4 → HalfspaceZ := ![
  ⟨0, 0, 0, 0, 4⟩,
  ⟨2, 0, 0, 0, 12⟩,
  ⟨-1, 1, 0, 0, 12⟩,
  ⟨-1, -1, 0, 0, 12⟩]

private def ballValue (z p : R4) : ℝ :=
  (z 0 - p 0) ^ 2 + 3 * (z 1 - p 1) ^ 2 + (z 2 - p 2) ^ 2 + 3 * (z 3 - p 3) ^ 2

private def InBalls (z : R4) : Prop :=
  ∀ m : Fin 4, ballValue z (site m).normalR ≤ (site m).d

private def row : Fin 5 → HalfspaceZ := ![
  ⟨-20, 40, 10, 0, 0⟩,
  ⟨-20, -40, 10, 0, 0⟩,
  ⟨10, 0, -20, 40, 0⟩,
  ⟨10, 0, -20, -40, 0⟩,
  ⟨20, 0, 20, 0, -3⟩]

private def scoreR4 (j : Fin 5) (z : R4) : ℝ :=
  dotR (row j).normalR z + (row j).d

private inductive Cut where
  | wall (j : Fin 5)
  | tangent (m : Fin 4) (u v w t : Int)

-- Each tangent uses displacement `(u, v, w, t) / 127` from `(site m)`.
private def facet (k : Fin 5) : Cut → HalfspaceZ
  | .wall j =>
    let a := row j
    let b := row k
    ⟨a.a0 - b.a0, a.a1 - b.a1, a.a2 - b.a2, a.a3 - b.a3, b.d - a.d⟩
  | .tangent m u v w t =>
    let p := site m
    ⟨254 * u, 762 * v, 254 * w, 762 * t,
      16129 * p.d + u * (u + 254 * p.a0) + 3 * v * (v + 254 * p.a1) +
        w * (w + 254 * p.a2) + 3 * t * (t + 254 * p.a3)⟩

private theorem facet_holds {k : Fin 5} {z : R4} (hz : InBalls z)
    (hs : ∀ j, scoreR4 j z ≤ scoreR4 k z) (cut : Cut) : (facet k cut).holds z := by
  cases cut with
  | wall j =>
    have h := hs j
    simp [scoreR4, facet, HalfspaceZ.holds, dotR, HalfspaceZ.normalR] at h ⊢
    linarith
  | tangent m u v w t =>
    have h := hz m
    simp only [ballValue, HalfspaceZ.normalR, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    simp [facet, HalfspaceZ.holds, dotR, HalfspaceZ.normalR]
    nlinarith only [h,
      sq_nonneg (127 * (z 0 - (site m).a0) - u),
      sq_nonneg (127 * (z 1 - (site m).a1) - v),
      sq_nonneg (127 * (z 2 - (site m).a2) - w),
      sq_nonneg (127 * (z 3 - (site m).a3) - t)]

private def metricSideMid : MetricBoundZ := ⟨1, 3, 0, 0, 12, 14, 25⟩
private def metricAll : MetricBoundZ := ⟨1, 3, 0, 0, 12, 179, 200⟩

-- Cell 0: 10 facets, 25 simple vertices, exact max Plane-1 Q/12 = 0.559630
private def firstSideCuts : BTree Cut :=
  (.node (.node (.node (.node (.leaf (.wall 1)) (.leaf (.tangent 1 (-439) (-1) 15 (-13)))) (.leaf (.tangent 1 (-308) 108 (-170) 105))) (.node (.leaf (.wall 3)) (.leaf (.tangent 1 (-410) 0 105 70)))) (.node (.node (.node (.leaf (.wall 2)) (.leaf (.tangent 1 (-441) (-1) (-24) 14))) (.leaf (.tangent 3 230 217 (-16) 2))) (.node (.leaf (.wall 4)) (.leaf (.tangent 1 (-358) 142 44 (-31))))))

private def firstSideVertices : BTree VertexCertZ :=
  (.node (.node (.node (.node (.node (.leaf ⟨⟨3, 0, 3, 0, 50⟩, 0, 1, 2, 3, 10, 4, 2, 1⟩) (.leaf ⟨⟨338909851, 1390159461, 4614070139, -4596529677, 1363572330⟩, 2, 3, 5, 7, 20, 17, 4, 10⟩)) (.node (.leaf ⟨⟨-36372576, 0, 155236665, -68699639, 32487870⟩, 0, 3, 7, 8, 21, 5, 7, 4⟩) (.leaf ⟨⟨-100306190700, 44488388758, 30754164261, 16202396099, 67732050210⟩, 6, 7, 8, 9, 19, 9, 23, 21⟩))) (.node (.node (.leaf ⟨⟨-3929825, 0, 17064611, -15745827, 4484370⟩, 0, 2, 3, 7, 16, 8, 5, 0⟩) (.leaf ⟨⟨-1158517965, 8152474911, 39294260901, 1037662745, 6834297990⟩, 3, 5, 6, 7, 22, 21, 16, 13⟩)) (.leaf ⟨⟨-7664907, 2499561, -10997655, 0, 5592572⟩, 1, 2, 4, 9, 18, 15, 1, 11⟩))) (.node (.node (.node (.leaf ⟨⟨-318181, 0, 1519231, 1378059, 821690⟩, 0, 1, 3, 6, 13, 7, 3, 0⟩) (.leaf ⟨⟨-22283165112, 12907192426, -30749676420, -6557308945, 15763875762⟩, 2, 4, 7, 9, 23, 19, 12, 17⟩)) (.leaf ⟨⟨13905197, 12071073, -2189567, 0, 17156430⟩, 1, 2, 3, 5, 16, 13, 11, 0⟩)) (.node (.node (.leaf ⟨⟨-10940160, 0, -6790128, -3112524, 7468997⟩, 0, 2, 8, 9, 19, 9, 1, 5⟩) (.leaf ⟨⟨-342723588114, 514396092757, 374360190735, 456591586243, 391025980710⟩, 4, 5, 6, 7, 20, 23, 17, 14⟩)) (.leaf ⟨⟨-22645287543, 111151360579, 137736044121, 231437359327, 102609087390⟩, 1, 4, 5, 6, 22, 13, 15, 11⟩)))) (.node (.node (.node (.node (.leaf ⟨⟨-888, 0, -888, 0, 635⟩, 0, 1, 2, 9, 12, 6, 3, 0⟩) (.leaf ⟨⟨-8480092361, 11960125678, -19238395321, -3891398458, 9466606416⟩, 2, 4, 5, 7, 22, 16, 18, 11⟩)) (.leaf ⟨⟨-933723006, 0, 292606627, 153976321, 632379990⟩, 0, 6, 8, 9, 24, 6, 3, 7⟩)) (.node (.node (.leaf ⟨⟨-38303217, 0, 103672495, -106481784, 34884868⟩, 0, 2, 7, 8, 19, 8, 6, 4⟩) (.leaf ⟨⟨-12168493017, 612120837, 54266563809, -15702226687, 10480361310⟩, 3, 6, 7, 8, 24, 8, 7, 20⟩)) (.leaf ⟨⟨221606365, 620437087, 1798073181, 1802787199, 675834310⟩, 1, 3, 5, 6, 20, 14, 2, 10⟩))) (.node (.node (.node (.leaf ⟨⟨-11203574, 0, -2429706, 6580401, 8112760⟩, 0, 1, 6, 9, 15, 9, 1, 2⟩) (.leaf ⟨⟨-9332976969, 4251053189, -9244616217, -4317323753, 6372195282⟩, 2, 7, 8, 9, 24, 6, 18, 5⟩)) (.leaf ⟨⟨-190448287, 382439136, -700367135, 0, 334684116⟩, 1, 2, 4, 5, 17, 14, 10, 12⟩)) (.node (.node (.leaf ⟨⟨-20435439, 0, 86967552, -24894881, 17419320⟩, 0, 3, 6, 8, 21, 9, 8, 2⟩) (.leaf ⟨⟨-945587566293, 555006851759, -19720817814, 396746350984, 665073371400⟩, 4, 6, 7, 9, 24, 18, 15, 22⟩)) (.leaf ⟨⟨-30704559665, 6874839865, -11191642993, 21509527369, 22593903250⟩, 1, 4, 6, 9, 23, 3, 12, 14⟩)))))

-- Cell 2: 19 facets, 69 simple vertices, exact max Plane-1 Q/12 = 0.894212
private def secondSideCuts : BTree Cut :=
  (.node (.node (.node (.node (.node (.leaf (.wall 0)) (.leaf (.tangent 1 (-379) 74 (-174) 43))) (.leaf (.tangent 3 203 223 (-57) 1))) (.node (.leaf (.tangent 1 (-312) (-115) (-192) 87)) (.leaf (.tangent 1 (-417) 2 (-110) 48)))) (.node (.node (.node (.leaf (.wall 3)) (.leaf (.tangent 3 375 131 (-37) 12))) (.leaf (.tangent 3 55 228 (-77) 102))) (.node (.leaf (.tangent 2 366 (-127) 7 66)) (.leaf (.tangent 3 276 170 58 94))))) (.node (.node (.node (.node (.leaf (.wall 1)) (.leaf (.tangent 0 252 0 (-40) 14))) (.leaf (.tangent 2 69 (-232) (-105) 73))) (.node (.leaf (.tangent 3 44 221 (-215) (-1))) (.leaf (.tangent 2 371 (-134) (-55) (-1))))) (.node (.node (.leaf (.wall 4)) (.leaf (.tangent 2 225 (-217) 3 22))) (.node (.leaf (.tangent 1 (-390) (-6) (-38) 111)) (.leaf (.tangent 0 (-74) (-85) (-193) 1))))))

private def secondSideVertices : BTree VertexCertZ :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨⟨3, 0, 3, 0, 50⟩, 0, 1, 2, 3, 16, 4, 2, 1⟩) (.leaf ⟨⟨367861349478, 116301374135, -529602332592, 271444178501, 281246030598⟩, 8, 10, 14, 18, 68, 45, 52, 15⟩)) (.leaf ⟨⟨9973999164, 2283472483, -17596509213, 0, 6982541280⟩, 2, 5, 8, 18, 52, 28, 35, 5⟩)) (.node (.leaf ⟨⟨4630427, -4023057, -733649, 0, 5652770⟩, 1, 2, 3, 11, 29, 21, 17, 0⟩) (.leaf ⟨⟨-16445133723, 23116785, -47125022667, 25753451891, 22909104042⟩, 4, 7, 12, 16, 14, 51, 47, 23⟩))) (.node (.node (.leaf ⟨⟨-138555997, 83079676, 1022224031, 953664697, 452271130⟩, 0, 3, 7, 14, 40, 12, 9, 2⟩) (.leaf ⟨⟨1695213150, -4406972935, 26787168047, 26472135182, 9851148700⟩, 3, 6, 7, 14, 56, 8, 43, 20⟩)) (.node (.leaf ⟨⟨-2570099285, -2559233367, -3801975749, 1635326019, 3115876674⟩, 1, 4, 9, 15, 49, 18, 25, 22⟩) (.leaf ⟨⟨19359735953, -16691728969, 35530097375, 144353700506, 53887151560⟩, 6, 7, 9, 14, 63, 57, 40, 26⟩)))) (.node (.node (.node (.node (.leaf ⟨⟨14108175, 12261222, -2240121, 0, 17158970⟩, 0, 2, 3, 8, 28, 9, 5, 0⟩) (.leaf ⟨⟨163995204831, 23354284095, -262891833603, 146037153514, 113095281810⟩, 10, 14, 17, 18, 62, 55, 64, 61⟩)) (.leaf ⟨⟨270160066, -197422878, -604564775, 0, 289686746⟩, 2, 9, 11, 15, 66, 37, 18, 17⟩)) (.node (.leaf ⟨⟨136474337, -1399469191, 5712885257, 5581777381, 2203019470⟩, 1, 3, 6, 7, 40, 26, 2, 21⟩) (.leaf ⟨⟨976342839747, 275057918615, -1819957935273, 695516228469, 748068987222⟩, 5, 8, 10, 18, 64, 55, 32, 10⟩))) (.node (.node (.leaf ⟨⟨-1525545955, 1742932370, 4346173393, 6146721881, 3338500562⟩, 0, 7, 10, 14, 63, 15, 8, 13⟩) (.leaf ⟨⟨16996737679, 118372951, -506191383, 3094368826, 8648322810⟩, 3, 6, 17, 18, 62, 31, 43, 42⟩)) (.node (.leaf ⟨⟨1272542532, 442835339, -252724029, 0, 872154720⟩, 2, 3, 8, 18, 45, 32, 31, 4⟩) (.leaf ⟨⟨40186916594, -5603094377, -78433094533, 29955040720, 28329478774⟩, 6, 9, 13, 17, 67, 42, 58, 59⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨⟨-3398153, 0, 15858419, 14442429, 7552690⟩, 0, 1, 3, 7, 20, 8, 3, 0⟩) (.leaf ⟨⟨25244529339, -16278194327, -53897454285, 973042615, 24998215434⟩, 9, 11, 13, 15, 37, 67, 36, 59⟩)) (.leaf ⟨⟨1140794112, 51912311, -2492181300, 0, 755257062⟩, 2, 5, 15, 17, 54, 39, 35, 33⟩)) (.node (.leaf ⟨⟨-3053609, -15583959, -23832221, 0, 17337024⟩, 1, 2, 9, 15, 36, 24, 19, 17⟩) (.leaf ⟨⟨-70690404279, 91641670809, -1400200329003, 757790338103, 501176107374⟩, 4, 10, 15, 16, 53, 51, 47, 49⟩))) (.node (.node (.leaf ⟨⟨-5122095105, 35608681549, -37566498921, 11275378687, 38255334462⟩, 0, 5, 8, 10, 52, 15, 11, 5⟩) (.leaf ⟨⟨45580711483, -988755214, -3822360494, 5834097302, 23182934330⟩, 3, 6, 13, 17, 60, 30, 44, 41⟩)) (.node (.leaf ⟨⟨285133717, -4294673779, 15839248973, 15960260221, 6388094158⟩, 1, 6, 7, 9, 56, 22, 27, 20⟩) (.leaf ⟨⟨200082813755, -795159863, -444082242383, 253689343586, 153793424696⟩, 6, 9, 10, 17, 65, 61, 60, 57⟩)))) (.node (.node (.node (.leaf ⟨⟨-276800058, 245148159, -603664270, 0, 341019130⟩, 0, 2, 5, 16, 33, 11, 7, 5⟩) (.leaf ⟨⟨-6465194592, -259773439, -12921652407, 0, 5986631664⟩, 2, 12, 15, 16, 51, 33, 7, 19⟩)) (.node (.leaf ⟨⟨-802184227, -696708806, -438436739, 969519422, 907776188⟩, 1, 4, 7, 9, 46, 26, 24, 23⟩) (.leaf ⟨⟨136748285952, 11105583313, -341554548156, 137941738176, 105175879818⟩, 5, 10, 15, 17, 65, 34, 55, 53⟩))) (.node (.node (.leaf ⟨⟨-5883093189, 2192217031, -3802808125, 3752430829, 4981908502⟩, 0, 7, 12, 16, 48, 7, 13, 3⟩) (.leaf ⟨⟨79265192021, -26007201863, -703613567855, 806886638267, 361777969610⟩, 4, 7, 9, 10, 63, 49, 47, 22⟩)) (.node (.leaf ⟨⟨263249700, -602345, -55780314, 0, 133761480⟩, 2, 3, 13, 17, 42, 39, 31, 29⟩) (.leaf ⟨⟨9604450309, 449854787, -3735198243, 4599196518, 5389649622⟩, 6, 14, 17, 18, 68, 44, 43, 61⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨⟨-1375, 0, -1375, 0, 1054⟩, 0, 1, 2, 12, 19, 7, 3, 0⟩) (.leaf ⟨⟨902164998249, 2259053479, -2187044106453, 1115807156278, 705560150472⟩, 9, 10, 15, 17, 54, 67, 58, 49⟩)) (.leaf ⟨⟨-2268588288, 1472236621, -12448935195, 0, 4324849872⟩, 2, 5, 15, 16, 53, 38, 6, 34⟩)) (.node (.leaf ⟨⟨4299797, -16601472, -17835499, 0, 18110200⟩, 1, 2, 9, 11, 36, 27, 16, 18⟩) (.leaf ⟨⟨249697039443, -22692717567, -1720803794901, 1226966463291, 636591145154⟩, 4, 9, 10, 15, 65, 50, 24, 46⟩))) (.node (.node (.leaf ⟨⟨2424249132, 2419005623, 926990540, 1296061679, 3159881920⟩, 0, 3, 8, 14, 45, 15, 8, 4⟩) (.leaf ⟨⟨55094794997, -15133171994, -2275766458, 8852959330, 35266306150⟩, 3, 6, 11, 13, 59, 29, 42, 21⟩)) (.node (.leaf ⟨⟨-9435715283, -4389305418, -11900424683, 2540773368, 8121128030⟩, 1, 4, 12, 15, 51, 19, 24, 23⟩) (.leaf ⟨⟨20660063903, -1378713795, -37030600091, 46414505998, 21691693472⟩, 6, 9, 10, 14, 63, 61, 56, 58⟩)))) (.node (.node (.node (.leaf ⟨⟨5753697, 176399970, -229446263, 0, 202727306⟩, 0, 2, 5, 8, 32, 10, 4, 6⟩) (.leaf ⟨⟨3005730106, -1965133608, -6423648005, 0, 2991693026⟩, 2, 11, 13, 15, 66, 39, 36, 29⟩)) (.node (.leaf ⟨⟨62990074, -194714544, 611616278, 606184197, 282394660⟩, 1, 3, 6, 11, 41, 27, 16, 20⟩) (.leaf ⟨⟨-29504641944, 85053176039, -861348194808, 355102434298, 291200477034⟩, 5, 10, 15, 16, 50, 33, 11, 54⟩))) (.node (.node (.leaf ⟨⟨-36080898795, 26255702936, -22574222271, 36385710329, 36279759546⟩, 0, 7, 10, 16, 47, 11, 14, 12⟩) (.leaf ⟨⟨230523031032, 86548950269, -6293101779, 39246735660, 161212270920⟩, 3, 8, 14, 18, 64, 43, 28, 9⟩)) (.node (.leaf ⟨⟨396281057, -133309544, -78709148, 0, 271481550⟩, 2, 3, 11, 13, 41, 37, 30, 16⟩) (.leaf ⟨⟨9697177940, 478459757, -16382877308, 11146255456, 6958522151⟩, 6, 10, 14, 17, 68, 62, 58, 57⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨⟨-49798573, 0, -18725025, 23305161, 38082474⟩, 0, 1, 7, 12, 23, 14, 1, 2⟩) (.leaf ⟨⟨60812597501, -8330809873, -125470536940, 44003332850, 43289974126⟩, 9, 13, 15, 17, 39, 65, 60, 66⟩)) (.leaf ⟨⟨1203719334, 122889682, -2330380707, 0, 773564874⟩, 2, 5, 17, 18, 55, 31, 32, 34⟩)) (.node (.leaf ⟨⟨-213994807, -63946314, -299256559, 0, 177120550⟩, 1, 2, 12, 15, 38, 25, 18, 1⟩) (.leaf ⟨⟨-263082659943, -21802116783, -768343352613, 290648949923, 343193998650⟩, 4, 12, 15, 16, 38, 50, 48, 25⟩))) (.node (.node (.leaf ⟨⟨-215390925, 240796192, -363284649, 129875899, 277409148⟩, 0, 5, 10, 16, 53, 13, 6, 10⟩) (.leaf ⟨⟨95054488641, 3628714997, 8605324323, 28627595730, 49884676710⟩, 3, 6, 14, 18, 62, 45, 44, 40⟩)) (.node (.leaf ⟨⟨459758993, -2017753071, 6347972177, 6433912959, 2874833722⟩, 1, 6, 9, 11, 59, 17, 21, 26⟩) (.leaf ⟨⟨34191640291, -13135384261, -43624720037, 19645062149, 26899081838⟩, 6, 9, 11, 13, 66, 41, 60, 27⟩)))) (.node (.node (.node (.leaf ⟨⟨-147655386, 21608673, -176466950, 0, 117983000⟩, 0, 2, 12, 16, 38, 14, 6, 1⟩) (.leaf ⟨⟨679909314, -13856872, -1410863385, 0, 444319914⟩, 2, 13, 15, 17, 67, 34, 30, 37⟩)) (.node (.leaf ⟨⟨-988465977, -453110005, -803806505, 591604609, 848118446⟩, 1, 4, 7, 12, 48, 3, 25, 22⟩) (.leaf ⟨⟨471351669294, 76344093455, -965802742338, 380500027284, 338243485818⟩, 5, 10, 17, 18, 68, 35, 52, 54⟩))) (.node (.node (.leaf ⟨⟨4054729665, 8565748463, 1071889233, 6328618139, 9980911839⟩, 0, 8, 10, 14, 64, 12, 9, 10⟩) (.leaf ⟨⟨-487264579653, 338028673335, -4521288004737, 2997957678101, 1848689229462⟩, 4, 7, 10, 16, 13, 50, 48, 46⟩)) (.node (.leaf ⟨⟨257356050, 1321591, -54531501, 0, 130766820⟩, 2, 3, 17, 18, 44, 35, 28, 30⟩) (.leaf ⟨⟨16760051061, -4724363023, -33024884397, 105861890348, 41034146532⟩, 7, 9, 10, 14, 57, 12, 56, 46⟩)))))))

-- Cell 4: 12 facets, 33 simple vertices, exact max Plane-1 Q/12 = 0.559057
private def middleCuts : BTree Cut :=
  (.node (.node (.node (.node (.leaf (.wall 0)) (.leaf (.tangent 2 206 (-216) 64 (-46)))) (.leaf (.tangent 2 222 (-218) 6 26))) (.node (.node (.leaf (.wall 2)) (.leaf (.tangent 2 198 (-218) 109 10))) (.leaf (.tangent 3 344 117 185 19)))) (.node (.node (.node (.leaf (.wall 1)) (.leaf (.tangent 3 366 140 (-11) (-18)))) (.leaf (.tangent 2 379 (-124) (-41) (-18)))) (.node (.node (.leaf (.wall 3)) (.leaf (.tangent 3 210 217 66 1))) (.leaf (.tangent 0 (-56) 0 249 4)))))

private def middleVertices : BTree VertexCertZ :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨⟨3, 0, 3, 0, 50⟩, 0, 1, 2, 3, 6, 3, 2, 1⟩) (.leaf ⟨⟨416195909148, -62716745692, 692322423561, -156941098464, 288265294182⟩, 6, 7, 8, 10, 12, 31, 19, 24⟩)) (.leaf ⟨⟨39080887609, -2888348511, 11108772593, 19475834265, 18708803070⟩, 2, 4, 5, 6, 28, 18, 17, 13⟩)) (.node (.leaf ⟨⟨87534952, -345329073, 1214332328, 1190427105, 610519480⟩, 1, 2, 7, 10, 19, 12, 7, 1⟩) (.leaf ⟨⟨9906720229, 1631480031, 18597182589, -20511357961, 7500062470⟩, 3, 6, 7, 8, 32, 10, 26, 25⟩))) (.node (.node (.leaf ⟨⟨53653053, 139715788, 404499613, 402850708, 200828910⟩, 0, 2, 7, 11, 20, 5, 3, 1⟩) (.leaf ⟨⟨12514686563, 28120941898, 83236566147, 83277250790, 41173159970⟩, 2, 6, 7, 11, 25, 4, 21, 19⟩)) (.node (.leaf ⟨⟨2265034521, -7704064146, 25343177112, -6502547621, 11956862040⟩, 1, 7, 8, 10, 32, 11, 8, 10⟩) (.leaf ⟨⟨302149705221, -33961636498, 151000595583, 97215331484, 150550082694⟩, 4, 5, 6, 10, 31, 17, 29, 16⟩)))) (.node (.node (.node (.leaf ⟨⟨-557065, 0, 2611927, -2376744, 1278890⟩, 0, 1, 3, 7, 10, 5, 1, 0⟩) (.leaf ⟨⟨120970256523, -717127318, 16360053561, 42391409928, 56149436850⟩, 2, 5, 6, 9, 30, 21, 14, 16⟩)) (.node (.leaf ⟨⟨-34125215, -236466595, 1259189721, -1206452797, 589408270⟩, 1, 3, 7, 8, 24, 12, 9, 2⟩) (.leaf ⟨⟨119579186769, 12861415007, 158924456325, -183005226069, 77520359310⟩, 3, 6, 8, 9, 30, 23, 27, 24⟩))) (.node (.node (.leaf ⟨⟨2322583, -2018616, -368905, 0, 2823210⟩, 1, 2, 3, 4, 13, 9, 7, 0⟩) (.leaf ⟨⟨30168656789, -10569263989, -1423780343, -4589056617, 20391029830⟩, 3, 4, 5, 8, 29, 23, 9, 13⟩)) (.node (.leaf ⟨⟨63433679, 371046, -13471931, 0, 31819850⟩, 2, 3, 5, 9, 23, 18, 15, 13⟩) (.leaf ⟨⟨267198770733, -7274823741, 174552450753, -144049944929, 136093046838⟩, 5, 6, 8, 9, 26, 23, 18, 31⟩))))) (.node (.node (.node (.node (.leaf ⟨⟨-550207, 0, 2618785, 2376744, 1393190⟩, 0, 1, 2, 7, 8, 4, 2, 0⟩) (.leaf ⟨⟨8240385739, -1172900587, 7315692265, 8989907423, 5145083690⟩, 2, 4, 6, 10, 28, 19, 7, 16⟩)) (.node (.leaf ⟨⟨314423455, -287927995, 11096031, -60432427, 390259570⟩, 1, 3, 4, 8, 22, 11, 10, 6⟩) (.leaf ⟨⟨36292281317, 12163096982, 76558820373, -83277250790, 31395198830⟩, 3, 6, 7, 11, 20, 5, 27, 24⟩))) (.node (.node (.leaf ⟨⟨42342295, 130064500, 406057239, -402850708, 183894730⟩, 0, 3, 7, 11, 25, 4, 3, 2⟩) (.leaf ⟨⟨65257873588, 16263775219, 15551737090, 28925590337, 39208202000⟩, 2, 6, 9, 11, 27, 15, 20, 18⟩)) (.node (.leaf ⟨⟨74286647, -23278218, -14919491, 0, 48695610⟩, 2, 3, 4, 5, 22, 16, 14, 6⟩) (.leaf ⟨⟨108199097181, -28036458313, 38728184433, -3754806841, 65123702874⟩, 4, 5, 8, 10, 31, 11, 28, 22⟩)))) (.node (.node (.node (.leaf ⟨⟨4603303, 4009344, -742489, 0, 5444490⟩, 0, 2, 3, 11, 15, 5, 4, 0⟩) (.leaf ⟨⟨251501077722, -52626020953, 503839450458, 549388514955, 231016065780⟩, 2, 6, 7, 10, 32, 8, 17, 20⟩)) (.node (.leaf ⟨⟨2738113191, -2811766546, 1421246422, -208417251, 3755443340⟩, 1, 4, 8, 10, 29, 12, 7, 9⟩) (.leaf ⟨⟨16239169252, 4612243901, 25795089790, -28925590337, 12390556880⟩, 3, 6, 9, 11, 21, 15, 25, 26⟩))) (.node (.node (.leaf ⟨⟨56989130, -68125769, 74093106, 80953751, 98488500⟩, 1, 2, 4, 10, 17, 11, 8, 6⟩) (.leaf ⟨⟨19387693209, -432997184, 9820162017, -13900365777, 10222927230⟩, 3, 5, 8, 9, 30, 26, 14, 22⟩)) (.node (.leaf ⟨⟨51207701, 22718564, -9921089, 0, 38411150⟩, 2, 3, 9, 11, 27, 21, 3, 14⟩) (.leaf ⟨⟨869675382207, -99888819461, 641434153971, -116869408667, 451200468438⟩, 5, 6, 8, 10, 32, 29, 28, 30⟩))))))

private def cert (k : Fin 5) (m : MetricBoundZ) (cuts : BTree Cut)
    (vertices : BTree VertexCertZ) : PolyCertZ :=
  ⟨cuts.map (facet k), vertices, m⟩

private theorem firstSide_checked : (cert 0 metricSideMid firstSideCuts firstSideVertices).check = true := by
  decide +kernel

private theorem secondSide_checked : (cert 2 metricAll secondSideCuts secondSideVertices).check = true := by
  decide +kernel

private theorem middle_checked : (cert 4 metricSideMid middleCuts middleVertices).check = true := by
  decide +kernel

private lemma representative_firstPlane_bound {k : Fin 5} {m : MetricBoundZ}
    {cuts : BTree Cut} {vertices : BTree VertexCertZ}
    (hg : m.g0 = 1 ∧ m.g1 = 3 ∧ m.g2 = 0 ∧ m.g3 = 0 ∧ m.gDen = 12)
    (hc : (cert k m cuts vertices).check = true)
    {z w : R4} (hz : InBalls z) (hw : InBalls w)
    (hs : ∀ j, scoreR4 j z ≤ scoreR4 k z) (ht : ∀ j, scoreR4 j w ≤ scoreR4 k w) :
    ((z 0 - w 0) ^ 2 + 3 * (z 1 - w 1) ^ 2) / 12 ≤ m.D2 := by
  have hf {x : R4} (hx : InBalls x) (hp : ∀ j, scoreR4 j x ≤ scoreR4 k x) :
      ∀ h ∈ (cert k m cuts vertices).facets.toList, h.holds x := by
    intro h hh
    change h ∈ (cuts.map (facet k)).toList at hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, _, rfl⟩ := hh
    exact facet_holds hx hp c
  have h := (cert k m cuts vertices).diam_le hc (hf hz hs) (hf hw ht)
  rcases hg with ⟨h0, h1, h2, h3, hD⟩
  change distSqG m.gR4 z w ≤ m.D2 at h
  simp only [distSqG, MetricBoundZ.gR4, h0, h1, h2, h3, hD, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_div, zero_mul, add_zero] at h
  linarith

private def flipB (z : R4) : R4 := ![z 0, -z 1, z 2, z 3]
private def flipD (z : R4) : R4 := ![z 0, z 1, z 2, -z 3]

private lemma flipB_inBalls {z : R4} (hz : InBalls z) : InBalls (flipB z) := by
  intro m
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  fin_cases m <;>
    simp [flipB, ballValue, site, HalfspaceZ.normalR] at h0 h1 h2 h3 ⊢ <;>
    linarith

private lemma flipD_inBalls {z : R4} (hz : InBalls z) : InBalls (flipD z) := by
  intro m
  have h := hz m
  fin_cases m <;>
    simp [flipD, ballValue, site, HalfspaceZ.normalR] at h ⊢ <;>
    linarith

private lemma r4_cell_side_or_mid {j : Fin 5} (hj : j = 0 ∨ j = 1 ∨ j = 4)
    {z w : R4} (hz : InBalls z) (hw : InBalls w)
    (hs : ∀ j', scoreR4 j' z ≤ scoreR4 j z) (ht : ∀ j', scoreR4 j' w ≤ scoreR4 j w) :
    ((z 0 - w 0) ^ 2 + 3 * (z 1 - w 1) ^ 2) / 12 ≤ 14 / 25 := by
  rcases hj with rfl | rfl | rfl
  · have h := representative_firstPlane_bound ⟨rfl, rfl, rfl, rfl, rfl⟩ firstSide_checked hz hw hs ht
    simpa [metricSideMid, MetricBoundZ.D2] using h
  · let perm : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
    have hsc : ∀ (u : R4) (l : Fin 5), scoreR4 l (flipB u) = scoreR4 (perm l) u := by
      intro u l; fin_cases l <;>
        simp [perm, flipB, scoreR4, row, HalfspaceZ.normalR, dotR]
    have hs' : ∀ l, scoreR4 l (flipB z) ≤ scoreR4 0 (flipB z) := fun l => by
      rw [hsc z l, hsc z 0]; exact hs (perm l)
    have ht' : ∀ l, scoreR4 l (flipB w) ≤ scoreR4 0 (flipB w) := fun l => by
      rw [hsc w l, hsc w 0]; exact ht (perm l)
    have h := representative_firstPlane_bound ⟨rfl, rfl, rfl, rfl, rfl⟩ firstSide_checked
      (flipB_inBalls hz) (flipB_inBalls hw) hs' ht'
    simp only [flipB, metricSideMid, MetricBoundZ.D2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat] at h
    linarith
  · have h := representative_firstPlane_bound ⟨rfl, rfl, rfl, rfl, rfl⟩ middle_checked hz hw hs ht
    simpa [metricSideMid, MetricBoundZ.D2] using h

private lemma r4_cell_all (j : Fin 5)
    {z w : R4} (hz : InBalls z) (hw : InBalls w)
    (hs : ∀ j', scoreR4 j' z ≤ scoreR4 j z) (ht : ∀ j', scoreR4 j' w ≤ scoreR4 j w) :
    ((z 0 - w 0) ^ 2 + 3 * (z 1 - w 1) ^ 2) / 12 ≤ 179 / 200 := by
  fin_cases j
  · exact (r4_cell_side_or_mid (Or.inl rfl) hz hw hs ht).trans (by norm_num)
  · exact (r4_cell_side_or_mid (Or.inr (Or.inl rfl)) hz hw hs ht).trans (by norm_num)
  · have h := representative_firstPlane_bound ⟨rfl, rfl, rfl, rfl, rfl⟩ secondSide_checked hz hw hs ht
    simpa [metricAll, MetricBoundZ.D2] using h
  · let perm : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
    have hsc : ∀ (u : R4) (l : Fin 5), scoreR4 l (flipD u) = scoreR4 (perm l) u := by
      intro u l; fin_cases l <;>
        simp [perm, flipD, scoreR4, row, HalfspaceZ.normalR, dotR]
    have hs' : ∀ l, scoreR4 l (flipD z) ≤ scoreR4 2 (flipD z) := fun l => by
      rw [hsc z l, hsc z 2]; exact hs (perm l)
    have ht' : ∀ l, scoreR4 l (flipD w) ≤ scoreR4 2 (flipD w) := fun l => by
      rw [hsc w l, hsc w 2]; exact ht (perm l)
    have h := representative_firstPlane_bound ⟨rfl, rfl, rfl, rfl, rfl⟩ secondSide_checked
      (flipD_inBalls hz) (flipD_inBalls hw) hs' ht'
    simpa [flipD, metricAll, MetricBoundZ.D2] using h
  · exact (r4_cell_side_or_mid (Or.inr (Or.inr rfl)) hz hw hs ht).trans (by norm_num)

/-! ## Lifting from scaled frame coordinates to all adaptive frames `(k, θ)` on `H₃(1/3)` -/

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma inEquilateralHull_rotFirstPlane {x : E} (m : Fin 3) (hx : InEquilateralHull x) : InEquilateralHull (rotFirstPlane m x) := by
  refine ⟨?_, ?_⟩
  · rw [rotFirstPlane_norm]; exact hx.1
  · intro i
    have hc : contact false i = rotFirstPlane m (contact false (i - m)) := by
      rw [rotFirstPlane_contact, sub_add_cancel]
    rw [hc, (rotFirstPlane m).dist_eq]
    exact hx.2 (i - m)

private lemma frameCoords_eq_zero_rot (k : Fin 3) (θ : ℝ) (x : E) :
    frameCoords k θ x = frameCoords 0 θ (rotFirstPlane (-k) x) := by
  simpa only [add_neg_cancel] using (frameCoords_rotFirstPlane k (-k) θ x).symm

private lemma frameCoords_zero (θ : ℝ) (x : E) :
    frameCoords 0 θ x =
      ![2 * Real.sqrt 3 * x 0, 2 * x 1,
        2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3),
        2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)] := by
  ext j; fin_cases j <;> simp [frameCoords]

private lemma frameCoords_zero_inBalls {x : E} (hx : InEquilateralHull x) (θ : ℝ) :
    InBalls (frameCoords 0 θ x) := by
  rw [frameCoords_zero]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hp2 : (2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3)) ^ 2 +
      3 * (2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)) ^ 2 =
      12 * (x 2 ^ 2 + x 3 ^ 2) := by
    ring_nf; rw [root_sq]
    linear_combination 12 * (x 2 ^ 2 + x 3 ^ 2) * hsc
  have hnorm : ‖x‖ ^ 2 ≤ 1 / 3 := hx.1
  rw [norm_sq_eq_four] at hnorm
  have hd : ∀ i : Fin 3, dist x (contact false i) ^ 2 ≤ 1 := fun i => by
    have h1 := hx.2 i
    nlinarith [dist_nonneg (x := x) (y := contact false i)]
  intro m
  fin_cases m
  · simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0) ^ 2 + 3 * (2 * x 1) ^ 2 = 12 * (x 0 ^ 2 + x 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have h0 := hd 0
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h0
    simp [contact] at h0
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - 2) ^ 2 + 3 * (2 * x 1) ^ 2 =
        12 * ((x 0 - Real.sqrt 3 / 3) ^ 2 + x 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have h1 := hd 1
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h1
    simp [contact] at h1
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - -1) ^ 2 + 3 * (2 * x 1 - 1) ^ 2 =
        12 * ((x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - 1 / 2) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have h1' : (x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - 1 / 2) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
      convert h1 using 3; ring
    linarith
  · have h2 := hd 2
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h2
    simp [contact] at h2
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - -1) ^ 2 + 3 * (2 * x 1 - -1) ^ 2 =
        12 * ((x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - -(1 / 2)) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have h2' : (x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - -(1 / 2)) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
      convert h2 using 3; ring
    linarith

private lemma frameCoords_inBalls {x : E} (hx : InEquilateralHull x) (k : Fin 3) (θ : ℝ) :
    InBalls (frameCoords k θ x) := by
  rw [frameCoords_eq_zero_rot]
  exact frameCoords_zero_inBalls (inEquilateralHull_rotFirstPlane (-k) hx) θ

private lemma scoreR4_eq_10_mul_score (k : Fin 3) (θ : ℝ) (x : E) (j : Fin 5) :
    scoreR4 j (frameCoords k θ x) = 10 * score k θ x j := by
  fin_cases j <;> (simp [scoreR4, row, score, dotR, HalfspaceZ.normalR]; try ring)

private lemma mem_cell_imp_scoreR4 {k : Fin 3} {θ : ℝ} {j : Fin 5} {x : E}
    (hx : x ∈ cell k θ j) :
    ∀ j', scoreR4 j' (frameCoords k θ x) ≤ scoreR4 j (frameCoords k θ x) := by
  intro j'
  rw [scoreR4_eq_10_mul_score, scoreR4_eq_10_mul_score]
  have h := hx j'
  linarith

private lemma firstPlane_dist_sq_eq_frameCoords (k : Fin 3) (θ : ℝ) (x y : E) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 =
      ((frameCoords k θ x 0 - frameCoords k θ y 0) ^ 2 +
        3 * (frameCoords k θ x 1 - frameCoords k θ y 1) ^ 2) / 12 := by
  rw [frameCoords_eq_zero_rot k θ x, frameCoords_eq_zero_rot k θ y,
    frameCoords_zero, frameCoords_zero]
  have hrot := rotFirstPlane_firstPlane_dist_sq (-k) x y
  rw [← hrot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf; rw [root_sq]; ring

/-- In every frame `(k, θ)`, cells `0`, `1`, and `4` have first-plane squared diameter at most
`14/25 = 0.56` across all of `H₃(1/3)`. -/
theorem cell_firstPlane_dist_sq_le_of_side_or_mid {k : Fin 3} {θ : ℝ} {j : Fin 5}
    (hj : j = 0 ∨ j = 1 ∨ j = 4) {x y : E}
    (hx : InEquilateralHull x) (hy : InEquilateralHull y) (hxc : x ∈ cell k θ j) (hyc : y ∈ cell k θ j) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 14 / 25 := by
  rw [firstPlane_dist_sq_eq_frameCoords k θ x y]
  exact r4_cell_side_or_mid hj (frameCoords_inBalls hx k θ) (frameCoords_inBalls hy k θ)
    (mem_cell_imp_scoreR4 hxc) (mem_cell_imp_scoreR4 hyc)

/-- In every frame `(k, θ)`, all five closed cells have first-plane squared diameter at most
`179/200 = 0.895 < 1` across all of `H₃(1/3)`. -/
theorem cell_firstPlane_dist_sq_le (k : Fin 3) (θ : ℝ) (j : Fin 5) {x y : E}
    (hx : InEquilateralHull x) (hy : InEquilateralHull y) (hxc : x ∈ cell k θ j) (hyc : y ∈ cell k θ j) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 179 / 200 := by
  rw [firstPlane_dist_sq_eq_frameCoords k θ x y]
  exact r4_cell_all j (frameCoords_inBalls hx k θ) (frameCoords_inBalls hy k θ)
    (mem_cell_imp_scoreR4 hxc) (mem_cell_imp_scoreR4 hyc)

/-- Every blocking unit chord `(p, q)` of frame `(k, θ)` in `H₃(1/3)` must have second-plane
squared span at least `21/200 = 0.105`. -/
theorem blocking_chord_secondPlane_span_ge (k : Fin 3) (θ : ℝ) (j : Fin 5) {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q) (hpc : p ∈ cell k θ j) (hqc : q ∈ cell k θ j)
    (hd : dist p q = 1) :
    21 / 200 ≤ (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 := by
  have hp1 := cell_firstPlane_dist_sq_le k θ j hp hq hpc hqc
  have hd2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 = 1 := by
    have h1 : dist p q ^ 2 = 1 := by rw [hd]; norm_num
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h1
    simpa only [PiLp.sub_apply] using h1
  linarith

/-- In cells `0`, `1`, and `4`, every blocking unit chord of frame `(k, θ)` in `H₃(1/3)`
must have second-plane squared span at least `11/25 = 0.44`. -/
theorem blocking_chord_secondPlane_span_ge_of_side_or_mid {k : Fin 3} {θ : ℝ} {j : Fin 5}
    (hj : j = 0 ∨ j = 1 ∨ j = 4) {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q) (hpc : p ∈ cell k θ j) (hqc : q ∈ cell k θ j)
    (hd : dist p q = 1) :
    11 / 25 ≤ (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 := by
  have hp1 := cell_firstPlane_dist_sq_le_of_side_or_mid hj hp hq hpc hqc
  have hd2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 = 1 := by
    have h1 : dist p q ^ 2 = 1 := by rw [hd]; norm_num
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h1
    simpa only [PiLp.sub_apply] using h1
  linarith

/-- Every subset `K ⊆ H₃(1/3)` whose second-plane projection has squared diameter `< 21/200`
around any centre in `ℝ²` is split by *every* adaptive frame `(k, θ)`. -/
theorem frameSplits_of_secondPlane_diam_sq_lt {K : Set E} (hK : ∀ x ∈ K, InEquilateralHull x)
    {δ : ℝ} (hδ : δ < 21 / 200)
    (hspan : ∀ x ∈ K, ∀ y ∈ K, (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 ≤ δ)
    (k : Fin 3) (θ : ℝ) :
    FrameSplits K k θ := by
  let δ' : ℝ := max δ 0
  have hδ'_lt : 179 / 200 + δ' < 1 := by
    dsimp [δ']
    rcases le_total δ 0 with hle | hge
    · rw [max_eq_right hle]; norm_num
    · rw [max_eq_left hge]; linarith
  have hδ'_pos : 0 ≤ 179 / 200 + δ' := by
    have : 0 ≤ δ' := le_max_right δ 0
    linarith
  refine ⟨Real.sqrt (179 / 200 + δ'), ?_, ?_⟩
  · calc
      Real.sqrt (179 / 200 + δ') < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hδ'_pos hδ'_lt
      _ = 1 := Real.sqrt_one
  · intro j x hx y hy hxc hyc
    have hp1 := cell_firstPlane_dist_sq_le k θ j (hK x hx) (hK y hy) hxc hyc
    have hp2 : (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 ≤ δ' :=
      (hspan x hx y hy).trans (le_max_left δ 0)
    have hdist2 : dist x y ^ 2 ≤ 179 / 200 + δ' := by
      rw [dist_eq_norm_sub, norm_sq_eq_four]
      simp only [PiLp.sub_apply]
      linarith
    exact Real.le_sqrt_of_sq_le hdist2

/-- `ThreeContactAdaptiveFrames.Statement` holds unconditionally on every admissible body in
`H₃(1/3)` whose second-plane projection has squared diameter strictly below `21/200`. -/
theorem exists_frameSplits_of_admissible_secondPlane_diam_sq_lt {K : Set E} (hK : Admissible K)
    {δ : ℝ} (hδ : δ < 21 / 200)
    (hspan : ∀ x ∈ K, ∀ y ∈ K, (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 ≤ δ) :
    ∃ k θ, FrameSplits K k θ :=
  ⟨0, 0, frameSplits_of_secondPlane_diam_sq_lt (admissible_subset_inEquilateralHull hK) hδ hspan 0 0⟩

end TruthMines.BorsukLowDimension.ThreeContactCellBounds
