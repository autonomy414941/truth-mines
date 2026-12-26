module

public import TruthMines.Results.BoundedCycleReset.Gap

/-!
# Choosing the time and size parameters

Write k for the integer root of the ambient state count N of order
exponent R. We allow a smaller state count n on the sink component.
We will force a density greater than k²/n on a specified cycle in
at most 2 floor(N/k) blocks.
-/

@[expose] public section

namespace TruthMines.Results.BoundedCycleReset

structure Scale (R k N : ℕ) : Prop where
  rpos : 0 < R
  base : 8 ≤ k
  many : R^2 ≤ k
  log : exponent R * logPower R ≤ k
  lo : k^(exponent R) ≤ N
  hi : N < (k+1)^(exponent R)

namespace Scale

variable {R k N r n a Z : ℕ} (H : Scale R k N)
include H

lemma pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 8) H.base

lemma le : k ≤ N := (Nat.le_self_pow (exponent_pos R).ne' _).trans H.lo

lemma rle : R ≤ k := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans H.many

lemma time : 0 < N/k := Nat.div_pos H.le H.pos

lemma cap : 2*(R^2*N)*k^2 ≤ N/k*k^6 := by
  have hk := H.pos
  have ht := H.time
  have h : N ≤ 2*(N/k)*k := by
    have := Nat.lt_mul_div_succ N hk
    have h' := Nat.mul_le_mul_right k (show N/k+1 ≤ 2*(N/k) by omega)
    linarith only [this,h']
  have hb : 4 ≤ k^2 := by nlinarith [H.base]
  calc
    _ ≤ 2*(k*(2*(N/k)*k))*k^2 := by gcongr; exact H.many
    _ = N/k*k^4 * 4 := by ring
    _ ≤ N/k*k^4 * k^2 := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

/-- The extra one in this quotient also covers the case of no rare cycles. -/
def waitScale (R k N a : ℕ) :=
  2*k^a*(R^2*N) / k^(next R a) + 1

lemma jump (a) : 2*k^a*(R^2*N) ≤ waitScale R k N a * k^(next R a) := by
  have hk := H.pos
  unfold waitScale
  rw [mul_comm (_ / _ + 1)]
  exact (Nat.lt_mul_div_succ _ (by positivity : 0 < k^(next R a))).le

lemma wait_bound (ha : next R a ≤ exponent R) :
    waitScale R k N a * k^(next R a) ≤ k^(a+3)*N := by
  have hk := H.pos
  have hj : k^(next R a) ≤ N := (Nat.pow_le_pow_right hk ha).trans H.lo
  have h : 2*k^a*(R^2*N) ≤ k^(a+2)*N := by
    rw [pow_add]
    have h2 : 2 ≤ k := by have := H.base; omega
    calc
      _ ≤ k * k^a * (k*N) := by gcongr; exact H.many
      _ = _ := by ring
  unfold waitScale
  rw [Nat.add_mul,one_mul]
  have hw := (Nat.div_mul_le_self (2*k^a*(R^2*N)) (k^(next R a))).trans h
  have h2 : 2 ≤ k := by have := H.base; omega
  have hh : N ≤ k^(a+2)*N := Nat.le_mul_of_pos_left _ (by positivity)
  have he := Nat.mul_le_mul_left (k^(a+2)*N) h2
  rw [show a+3=a+2+1 by omega,pow_succ k (a+2)]
  linarith only [hw,hj,hh,he]

lemma wait_le (ha : next R a ≤ exponent R) : waitScale R k N a ≤ N := by
  have hk := H.pos
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k^(next R a))
  refine (H.wait_bound ha).trans ?_
  rw [mul_comm N]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by
    have := next_large R a; omega))

lemma box (hr : r ≤ R) (a : ℕ) : 4*r*(k^a*k^6) ≤ k^(a+8) := by
  have hl := hr.trans H.rle
  have h4 : 4 ≤ k := by have := H.base; omega
  calc
    _ ≤ k*k*(k^a*k^6) := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma steps (hr : r ≤ R) (ha : next R a ≤ exponent R) :
    (k^(a+8)+1)^r * (2*waitScale R k N a*k^2+1) ≤ N/k := by
  have hk := H.pos
  have h2 : 2 ≤ k := by have := H.base; omega
  have h3 : 3 ≤ k := by have := H.base; omega
  let E := waitScale R k N a
  have he : 0 < E := Nat.succ_pos _
  have hb : k^(a+8)+1 ≤ k^(a+9) := by
    have h := Nat.mul_le_mul_left (k^(a+8)) h2
    have : 0 < k^(a+8) := by positivity
    rw [show a+9=a+8+1 by omega,pow_succ k (a+8)]
    omega
  have hu : (k^(a+8)+1)^r ≤ k^((a+9)*R) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have ht : 2*E*k^2+1 ≤ k^3*E := by
    have h : 0 < k^2*E := by positivity
    linarith only [Nat.mul_le_mul_right (k^2*E) h3,h]
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k^(next R a))
  calc
    _ ≤ k^((a+9)*R) * (k^3*E) * k * k^(next R a) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu ht))
    _ = k^((a+9)*R+4) * (E * k^(next R a)) := by rw [pow_add]; ring
    _ ≤ k^((a+9)*R+4) * (k^(a+3)*N) := Nat.mul_le_mul_left _ (H.wait_bound ha)
    _ = k^((a+9)*R+4+(a+3)) * N := by rw [pow_add k _ (a+3),← mul_assoc]
    _ ≤ N * k^(next R a) := by
      rw [mul_comm N]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by unfold next; nlinarith))


lemma logarithm (hn : n ≤ N) (hr : r ≤ R) (ha : next R a ≤ exponent R)
    (hz : Z ≤ r*((R^2*N)^(4^r)*n)) :
    Z*n^2*r*waitScale R k N a < 2^(k^2) := by
  have hk := H.pos
  have hN := hk.trans_le H.le
  have hr' := (hr.trans H.rle).trans H.le
  have hB : R^2*N ≤ N^2 := by rw [sq N]; exact Nat.mul_le_mul_right _ (H.many.trans H.le)
  have he : (R^2*N)^(4^r) ≤ (N^2)^(4^R) :=
    (Nat.pow_le_pow_left hB _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) hr))
  have hz' := hz.trans (Nat.mul_le_mul hr' (Nat.mul_le_mul he hn))
  have hl : 0 < logPower R := by unfold logPower; omega
  calc
    _ ≤ N*((N^2)^(4^R)*N)*N^2*N*N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hz' (Nat.pow_le_pow_left hn 2)) hr')
        (H.wait_le ha)
    _ = N^(logPower R) := by unfold logPower; rw [pow_add,pow_mul]; ring
    _ < ((k+1)^(exponent R))^(logPower R) := Nat.pow_lt_pow_left H.hi hl.ne'
    _ ≤ (2^k)^(exponent R * logPower R) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)) _
    _ ≤ 2^(k^2) := by
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ H.log)

theorem grow {ι : Type*} [Fintype ι] {hit : ℕ → (ι → ℕ) → Prop}
    {d : (ι → ℕ) → ι → ℚ} {P : ι → ι → ℚ} {p : ι → ℚ}
    (hn : n ≤ N) (hr : Fintype.card ι ≤ R) (hkn : k^2 < n)
    (hz : Z ≤ Fintype.card ι * ((R^2*N)^(4^Fintype.card ι)*n))
    (Q : Process hit d P p (R^2*N) Z n) (j : ι) :
    ∃ x, hit (N/k+N/k) x ∧ ((k^2:ℕ):ℚ) < d x j := by
  obtain ⟨a,_,ha,hb,hg⟩ := gap hr H.rle H.pos Q.prob Q.unit
  have hk := H.pos
  have hT : N/k ≤ R^2*N :=
    (Nat.div_le_self N k).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos H.rpos))
  exact Q.grow j (U := k^6) (A := k^a) (J := k^(next R a)) (D := k^(a+8))
    (E := waitScale R k N a) (L := k^2)
    ⟨H.time,hT,H.cap,hb,hg,H.box hr a,Nat.pow_pos hk,Nat.succ_pos _,H.jump a,
      H.logarithm hn hr ha hz,H.steps hr ha⟩ hkn

end Scale
end TruthMines.Results.BoundedCycleReset
