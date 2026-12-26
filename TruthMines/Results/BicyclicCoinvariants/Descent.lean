module

public import TruthMines.Results.BicyclicCoinvariants.Tangent
import Mathlib.Tactic.NoncommRing

/-!
# The pair of relations after a change of level
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

/-- One step beyond the first p-divisibility multiplies the relation
by p and by an invertible right factor. -/
theorem step_p (hp : 3 ≤ p) (D : Mat p s) :
    ∃ V : Mat p s, IsUnit V ∧ step ((p : Mat p s)*D) = (p : Mat p s)^2 * D * V := by
  obtain ⟨U, hu, he⟩ := step_formula ((p : Mat p s)*D) (by simp)
  let B := (p : Mat p s)*D
  refine ⟨D*B^(p-2)+U, unit_one ?_, ?_⟩
  · simp [B, hu, zero_pow (show p-2 ≠ 0 by omega)]
  · rw [he, show B^p = B*B*B^(p-2) by
          rw [← pow_two, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ p)]]
    have h : B*B = (p : Mat p s)^2*(D*D) := by
      unfold B
      rw [← pow_two, (Nat.cast_commute p D).mul_pow, pow_two D]
    rw [h, mul_add, ← mul_assoc (p : Mat p s), ← pow_two]
    noncomm_ring

private theorem step_congr (A B G : Mat p s) (ha : ∀ Z, Commute A Z) :
    ∃ Q, step (A*G+B) = A*Q + step B := by
  have he (n : ℕ) : ∃ Q : Mat p s, (1+(A*G+B)) ^ n = A*Q + (1+B)^n := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨Q*(1+(A*G+B))+(1+B)^n*G, ?_⟩
      rw [pow_succ, hQ, pow_succ, mul_add A, ← mul_assoc A ((1+B)^n),
        (ha ((1+B)^n)).eq]
      simp only [mul_add, add_mul, mul_one, mul_assoc]
      abel
  obtain ⟨Q, hQ⟩ := he p
  refine ⟨Q, ?_⟩
  rw [step, step, hQ, add_sub_assoc]

theorem raise_level (hp : 3 ≤ p) (T : Mat p s) (j k : ℕ) (G D : Mat p s)
    (hD : omegaAt j T = omegaAt j (Y p s) * G + (p : Mat p s)*D) :
    ∃ Q U : Mat p s, IsUnit U ∧
      omegaAt (j+k) T = omegaAt j (Y p s)*Q + (p : Mat p s)^(k+1)*D*U := by
  induction k with
  | zero => exact ⟨G, 1, isUnit_one, by simpa⟩
  | succ k ih =>
    obtain ⟨Q, U, hU, he⟩ := ih
    let W := (p : Mat p s)^k * D * U
    have hw : (p : Mat p s)^(k+1)*D*U = (p : Mat p s)*W := by
      simp only [W, pow_succ', mul_assoc]
    obtain ⟨V, hV, hd⟩ := step_p hp W
    obtain ⟨Q', hQ⟩ := step_congr _ ((p : Mat p s)*W) Q (central_Y j)
    refine ⟨Q', U*V, hU.mul hV, ?_⟩
    rw [← Nat.add_assoc, omega_succ, he, hw, hQ, hd, show k+1+1=2+k by omega,
      pow_add]
    simp only [W, mul_assoc]

private theorem swap (A D L K : Mat p s) (hL : IsUnit L) :
    imageOf (A*L+(p : Mat p s)*D*K) ⊔ imageOf D = imageOf A ⊔ imageOf D := by
  rw [Nat.cast_comm p D, mul_assoc D, sup_comm, image_pair', image_mul_unit _ hL,
    sup_comm]

private theorem exchange (hp : 3 ≤ p) (A D L K : Mat p s) (ha : ∀ Z, Commute A Z)
    (hL : IsUnit L) (hK : IsUnit K) :
    imageOf (step A) ⊔ imageOf (A*L+(p : Mat p s)*D*K) =
      imageOf (A*L+(p : Mat p s)*D*K) ⊔ imageOf ((p : Mat p s)^2*D) := by
  obtain ⟨J, hJ, hLJ⟩ : ∃ J, IsUnit J ∧ L*J = 1 := by
    obtain ⟨u, rfl⟩ := hL
    exact ⟨↑(u⁻¹), u⁻¹.isUnit, u.mul_inv⟩
  let R := A*L+(p : Mat p s)*D*K
  let Z := -(D*K*J)
  let B := (p : Mat p s)*Z
  have hd : (1+A) - (1+B) = R*J := by
    simp [R, B, Z, add_mul, mul_assoc, hLJ]
  have hcom : Commute (1+A) (1+B) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right (ha B))
  obtain ⟨Q, he⟩ := hcom.sub_dvd_pow_sub_pow p
  have hm : step A = R*(J*Q) + step B := by
    rw [step, step, ← mul_assoc, ← hd, ← he]
    abel
  obtain ⟨V, hV, hv⟩ := step_p hp Z
  have hz : step B = (p : Mat p s)^2*D*(-(K*J)*V) := by
    rw [show step B = _ from hv]
    simp only [Z, mul_neg, neg_mul, mul_assoc]
  rw [hm, sup_comm]
  change imageOf R ⊔ imageOf (R * (J*Q) + step B) = _
  rw [image_pair, hz, image_mul_unit _ ((hK.mul hJ).neg.mul hV)]

/-- Removing the scalar relation of the next balanced level replaces
the tangent relation by p² times its predecessor. -/
private theorem size_step (hp : 3 ≤ p) (j n : ℕ) (D L K : Mat p s)
    (hL : IsUnit L) (hK : IsUnit K) :
    let A := omegaAt j (Y p s)
    let U := A*L+(p : Mat p s)*D*K
    sizeAt (step A) U n = sizeAt A ((p : Mat p s)^2*D) n := by
  dsimp only
  rw [size_congr (exchange hp _ _ _ _ (central_Y j) hL hK),
    scale (regular_next j L D K hL), scale (regular_at j)]
  rw [size_congr (swap _ _ _ _ hL)]

/-- For unequal sides, the excess only shifts all Smith exponents. -/
theorem rectangle (hp : 3 ≤ p) (H C : Mat p s) (hh : IsUnit (H^p-H)) (j k n : ℕ) :
    let T := Y p s * H + (p : Mat p s)*C
    orderAt T (j+k) j n = p^(s*p^j*min n k) * orderAt T j j (n-k) := by
  let T := Y p s * H + (p : Mat p s)*C
  let A := omegaAt j (Y p s)
  obtain ⟨G, D, _, hD⟩ := layers hp H C hh j
  obtain ⟨Q, U, hU, he⟩ := raise_level hp T j k G D hD
  change sizeAt A (omegaAt (j+k) T) n =
    p^(s*p^j*min n k) * sizeAt A (omegaAt j T) (n-k)
  rw [he, show omegaAt j T = _ from hD, size_congr (image_pair A Q _),
    size_congr (image_pair A G _), pow_succ, mul_assoc _ _ D, size_congr
      (congrArg (imageOf A ⊔ ·) (image_mul_unit ((p : Mat p s)^k * ((p : Mat p s)*D)) hU))]
  exact scale (regular_at j) _ k n

/-- The balanced recurrence accounts for the first two p-adic digits. -/
theorem balanced (hp : 3 ≤ p) (H C : Mat p s) (hh : IsUnit (H^p-H)) (j n : ℕ) :
    let T := Y p s * H + (p : Mat p s)*C
    orderAt T (j+1) (j+1) n =
      p^(s*p^(j+1)*min n 1) * (p^(s*p^j*min (n-1) 1) * orderAt T j j (n-2)) := by
  let T := Y p s * H + (p : Mat p s)*C
  let A := omegaAt j (Y p s)
  obtain ⟨G, D, hG, hD⟩ := layers hp H C hh j
  obtain ⟨L, K, hL, hK, he⟩ := tangent_step hp _ G D (central_Y j)
    (residue_omega residue_Y _) hG
  let U := A*L+(p : Mat p s)*D*K
  have hb : omegaAt (j+1) T = omegaAt (j+1) (Y p s) * G^p + (p : Mat p s)*U := by
    rw [omega_succ, omega_succ, show omegaAt j T = _ from hD]
    exact he
  change sizeAt (omegaAt (j+1) (Y p s)) (omegaAt (j+1) T) n =
    _ * (_ * sizeAt A (omegaAt j T) (n-2))
  rw [hb, show omegaAt j T = _ from hD, size_congr (image_pair _ _ _),
    size_congr (image_pair A G _)]
  have hr := scale (regular_at (s := s) (p := p) (j+1)) U 1 n
  rw [pow_one] at hr
  rw [hr, omega_succ, size_step hp j _ D L K hL hK]
  have hr' := scale (regular_at (s := s) (p := p) j) ((p : Mat p s)*D) 1 (n-1)
  rw [pow_one, ← mul_assoc, ← pow_two, Nat.sub_sub] at hr'
  rw [hr']

end TruthMines.Results.BicyclicCoinvariants
