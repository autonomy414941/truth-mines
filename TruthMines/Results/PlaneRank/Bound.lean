module

public import TruthMines.Results.PlaneRank.Pencil
public import TruthMines.Results.PlaneRank.Swap
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# An unconditional lower bound on the p-rank of finite projective planes

For any order n and any prime p dividing n we gain a term asymptotic
to n^(3/4) / 8 over the classical bound 1 + n^(3/2). This advances the
lower-bound part of the Hamada–Sachar conjecture.

* Bruen and Ott (1990), de Caen, Godsil and Royle (1992), DOI
  10.1007/BF00125204, give the classical bound.
* Van Dam, "The Combinatorics of Dom de Caen", §7, reports a refinement
  by de Caen and Godsil using the rank of a matrix on anti-flags.
* We use the crossing viewpoint of OpenAI, "Euclidean geometry in the
  asymptotic spectrum of tensors", §4. Pivot the crossed wires on flags.
  For small orders use edges of a perspective pair. For large orders
  compress the noncollinearity tensor and exchange two routes through
  the residual. Their difference contains a full exterior square.
-/

@[expose] public section

open Matrix Configuration Configuration.ProjectivePlane
open scoped Classical

namespace TruthMines.Results.PlaneRank

variable (K : Type*) [Field K] {P L : Type*} [Membership P L]
  [Fintype P] [Fintype L] [ProjectivePlane P L]

private theorem pencil_lower (h : (order P L : K) = 0) :
    (order P L).choose 2 ≤ (residual (outside K P L)).rank := by
  obtain ⟨b,hb⟩ := pencil_rank K h
  let R := residual (outside K P L)
  rw [residual_submatrix K h] at hb
  have hh := rank_sub_bound (R.submatrix b b + 1) (R.submatrix b b)
  rw [add_sub_cancel_left, rank_one] at hh
  have hc := hh.trans (Nat.add_le_add hb (R.rank_submatrix_le b b))
  have hg := Edge.twice_card (order P L)
  let n := order P L
  change n.choose 2 ≤ R.rank
  rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one]
  have hi : n * n + n = Fintype.card (Edge n) * 2 := by rw [hg]; ring
  change Fintype.card (Edge n) ≤ n + R.rank at hc
  omega

private theorem simplify_product (m k : ℕ)
    (h : m * m * (m * m - 1) ≤ 2 * (2 * (m * k))) :
    m^3 - m ≤ 4 * k := by
  by_cases hm : m = 0
  · simp [hm]
  have hh : m * m * (m * m - 1) = m * (m^3 - m) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    congr 1 <;> ring
  rw [hh, show 2 * (2 * (m * k)) = m * (4 * k) by ring] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hm)

private theorem compressed_lower [Infinite K] (h : (order P L : K) = 0)
    (m : ℕ) (hm : 2*m < order P L) (hp : m^4 ≤ (order P L)^3) :
    m^3 - m ≤ 4 * (residual (outside K P L)).rank := by
  let E := outside K P L
  have hr : Fintype.card (Fin m) ^ 2 ≤ E.rank := by
    rw [Fintype.card_fin]
    have hh : (m^2)^2 ≤ E.rank ^ 2 := by
      rw [← pow_mul]
      exact hp.trans ((Nat.le_add_right _ _).trans (residual_bound K h))
    exact le_of_not_gt fun hgt => (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)).not_ge hh
  obtain ⟨a,b,Z,hZ⟩ := grid_inverse h (I := Fin m) (by rwa [Fintype.card_fin]) hr
  have hw := (exterior_bound (products E a b) Eᵀ Z hZ).trans
    (Nat.mul_le_mul_left 2 (swap_rank E a b))
  rw [Fintype.card_prod, Fintype.card_fin] at hw
  exact simplify_product _ _ hw

private theorem infinite_bound [Infinite K] (h : (order P L : K) = 0)
    (m : ℕ) (hm : 2*m < order P L) (hp : m^4 ≤ (order P L)^3) :
    let n := order P L
    4*n^3 + max (4*n.choose 2) (m^3 - m) ≤ 4*((incidence K P L).rank - 1)^2 := by
  have hh := (residual_bound K h).trans <|
    Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (outside_rank_lt K h)) _
  have := pencil_lower K h
  have := compressed_lower K h m hm hp
  dsimp only
  omega

/-- For every finite projective plane and every field of characteristic
dividing the order n, the incidence rank r satisfies
`(r - 1)^2 ≥ n^3 + max (n.choose 2) ((m^3 - m)/4)`
for each natural m with 2m < n and m^4 ≤ n^3. Take m = floor(n^(3/4))
once n > 16. The displayed division is over the rationals. -/
theorem incidence_rank_bound_proof (K P L : Type*) [Field K] [Membership P L]
    [Fintype P] [Fintype L] [ProjectivePlane P L] (h : (order P L : K) = 0)
    (m : ℕ) (hm : 2*m < order P L) (hp : m^4 ≤ (order P L)^3) :
    let n := order P L
    4*n^3 + max (4*n.choose 2) (m^3 - m) ≤ 4*((incidence K P L).rank - 1)^2 := by
  let j := algebraMap K (AlgebraicClosure K)
  have he : (incidence K P L).map j = incidence (AlgebraicClosure K) P L := by
    ext x l
    simp [incidence, apply_ite j]
  have h' : (order P L : AlgebraicClosure K) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg j h
  rw [← rank_map (incidence K P L) j, he]
  exact infinite_bound _ h' m hm hp

end TruthMines.Results.PlaneRank
