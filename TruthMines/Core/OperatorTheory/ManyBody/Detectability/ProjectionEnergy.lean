module

public import Mathlib.Tactic.NoncommRing
public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.PolynomialFilter

/-!
# Two-layer projection energies and spectral transfer

Internal matrix-order estimates for the physical amplification theorem. These facts provide no
separate abstract Hamiltonian API.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody

namespace Detectability.Internal.Energy

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I ℂ

theorem star_sub_sq_le_two (A B : Op) :
    star (A-B)*(A-B) ≤ (2 : ℕ) • (star A*A + star B*B) := by
  have h := star_mul_self_nonneg (A+B)
  apply sub_nonneg.mp
  convert h using 1
  simp only [two_nsmul, star_add, star_sub]
  noncomm_ring

omit [DecidableEq I] in
private theorem conj_by_projection (P Q : Op) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : star (P*Q)*(P*Q) = Q*P*Q := by
  calc
    _ = Q * (P*P) * Q := by
      rw [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
      simp only [mul_assoc]
    _ = _ := by rw [show P*P=P from hP.isIdempotentElem]

/-- The two-layer disturbance as a native Löwner-order inequality.
This is used on the actual coarse projections, not proposed as a duplicate general DL. -/
theorem two_layer_disturbance_le_energy {P Q : Op}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    1 - star (P*Q)*(P*Q) ≤ (3 : ℕ) • ((1-P)+(1-Q)) := by
  let U : Op := 1-P
  let V : Op := 1-Q
  have hU : IsStarProjection U := hP.one_sub
  have hV : IsStarProjection V := hQ.one_sub
  have hUV : U - U*V = U*Q := by
    dsimp [V]
    noncomm_ring
  have hU1 : U ≤ 1 := sub_le_self _ hP.nonneg
  have hVUV : V*U*V ≤ V := by
    have h := star_left_conjugate_le_conjugate hU1 V
    simpa only [hV.isSelfAdjoint.star_eq, mul_one, show V*V=V from hV.isIdempotentElem] using h
  have hUQ : Q*U*Q ≤ (2 : ℕ) • (U+V) := by
    have hb := star_sub_sq_le_two U (U*V)
    rw [hUV, conj_by_projection U Q hU hQ, conj_by_projection U V hU hV,
      hU.isSelfAdjoint.star_eq, show U*U=U from hU.isIdempotentElem] at hb
    have hm : U+V*U*V ≤ U+V := add_le_add_right hVUV U
    exact hb.trans (by simpa only [two_nsmul] using add_le_add hm hm)
  have hQe : (1 : Op) - Q*P*Q = V+Q*U*Q := by
    dsimp [U,V]
    have hQ2 : Q*Q=Q := hQ.isIdempotentElem
    rw [mul_sub, mul_one, sub_mul, hQ2]
    noncomm_ring
  calc
    _ = V + Q*U*Q := by rw [conj_by_projection P Q hP hQ, hQe]
    _ ≤ V + (2 : ℕ) • (U+V) := by
      simpa only [mul_assoc] using add_le_add_right hUQ V
    _ ≤ _ := by
      change V + (2 : ℕ) • (U+V) ≤ (3 : ℕ) • (U+V)
      have h3 : (1+2 : ℕ) • (U+V) = 1 • (U+V) + 2 • (U+V) := add_nsmul _ _ _
      change (3 : ℕ) • (U+V) = 1 • (U+V) + 2 • (U+V) at h3
      rw [one_nsmul] at h3
      rw [h3]
      have h : V ≤ U+V := by simpa only [zero_add] using add_le_add_left hU.nonneg V
      exact add_le_add_left h _

theorem isStarProjection_prod (xs : List Op)
    (hp : ∀ X ∈ xs, IsStarProjection X)
    (hc : ∀ X ∈ xs, ∀ Y ∈ xs, Commute X Y) :
    IsStarProjection xs.prod := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    apply (hp X (by simp)).mul
    · exact ih (fun Y hY => hp Y (by simp [hY]))
        (fun A hA B hB => hc A (by simp [hA]) B (by simp [hB]))
    · exact Commute.list_prod_right xs X (fun Y hY => hc X (by simp) Y (by simp [hY]))

theorem complement_prod_le_sum (xs : List Op)
    (hp : ∀ X ∈ xs, IsStarProjection X)
    (hc : ∀ X ∈ xs, ∀ Y ∈ xs, Commute X Y) :
    1 - xs.prod ≤ (xs.map fun P => 1-P).sum := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    have hP : IsStarProjection X := hp X (by simp)
    have hps (Y : Op) (hY : Y ∈ xs) : IsStarProjection Y := hp Y (by simp [hY])
    have hcs (Y : Op) (hY : Y ∈ xs) (Z : Op) (hZ : Z ∈ xs) : Commute Y Z :=
      hc Y (by simp [hY]) Z (by simp [hZ])
    have hS := isStarProjection_prod xs hps hcs
    have hC : Commute X xs.prod := Commute.list_prod_right xs X
      (fun Y hY => hc X (by simp) Y (by simp [hY]))
    have hcomp : Commute (1 - X) (1 - xs.prod) :=
      ((Commute.one_right (1 - X)).sub_right ((Commute.one_left xs.prod).sub_left hC))
    have hn : 0 ≤ (1-X)*(1-xs.prod) := (hP.one_sub.mul hS.one_sub hcomp).nonneg
    calc
      _ = ((1-X)+(1-xs.prod)) - (1-X)*(1-xs.prod) := by simp only [List.prod_cons]; noncomm_ring
      _ ≤ (1-X)+(1-xs.prod) := sub_le_self _ hn
      _ ≤ _ := by simpa only [List.map_cons, List.sum_cons] using add_le_add_right (ih hps hcs) (1-X)

theorem native_coarse_norm_defect (L R : List Op)
    (hL : ∀ P ∈ L, IsStarProjection P) (hR : ∀ P ∈ R, IsStarProjection P)
    (hLc : ∀ P ∈ L, ∀ Q ∈ L, Commute P Q) (hRc : ∀ P ∈ R, ∀ Q ∈ R, Commute P Q) :
    1 - star (L.prod*R.prod)*(L.prod*R.prod) ≤
      (3 : ℕ) • ((L.map fun P => 1-P).sum+(R.map fun P => 1-P).sum) := by
  have ht := two_layer_disturbance_le_energy (isStarProjection_prod L hL hLc)
    (isStarProjection_prod R hR hRc)
  refine ht.trans ?_
  have h := add_le_add (complement_prod_le_sum L hL hLc) (complement_prod_le_sum R hR hRc)
  exact nsmul_le_nsmul_right h 3

open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

/-- The matrix inequality applies directly to layers of the existing physical spin matrices. -/
theorem spin_coarse_norm_defect {Site : Type*} [Fintype Site] [DecidableEq Site] {d : Site → ℕ}
    (L R : List (SpinOp d))
    (hL : ∀ P ∈ L, IsStarProjection P) (hR : ∀ P ∈ R, IsStarProjection P)
    (hLc : ∀ P ∈ L, ∀ Q ∈ L, Commute P Q) (hRc : ∀ P ∈ R, ∀ Q ∈ R, Commute P Q) :
    1 - star (L.prod*R.prod)*(L.prod*R.prod) ≤
      (3 : ℕ) • ((L.map fun P => 1-P).sum+(R.map fun P => 1-P).sum) :=
  native_coarse_norm_defect L R hL hR hLc hRc

end Detectability.Internal.Energy

namespace Detectability.Internal.Energy

variable {I α : Type*} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I ℂ

def gram (A : Op) : Op := star A * A

@[simp] theorem gram_zero : gram (0 : Op) = 0 := by simp [gram]
omit [DecidableEq I] in
@[simp] theorem gram_neg (A : Op) : gram (-A) = gram A := by simp [gram, star_neg]

omit [DecidableEq I] in
theorem gram_nonneg (A : Op) : 0 ≤ gram A := star_mul_self_nonneg A

omit [DecidableEq I] in
theorem gram_projected (P Z : Op) (hp : IsStarProjection P) :
    gram (P*Z) = star Z * P * Z := by
  unfold gram
  rw [star_mul, hp.isSelfAdjoint.star_eq]
  calc
    _ = star Z * (P*P) * Z := by simp only [mul_assoc]
    _ = _ := by rw [show P*P=P from hp.isIdempotentElem]

theorem gram_projection_le (P Z : Op) (hp : IsStarProjection P) :
    gram (P*Z) ≤ gram Z := by
  rw [gram_projected P Z hp, gram]
  have h1 : P ≤ (1 : Op) := sub_nonneg.mp hp.one_sub.nonneg
  simpa only [mul_one] using star_left_conjugate_le_conjugate h1 Z

/-- Apply the passes in their execution order. -/
def advance (P : α → Op) : List α → Op → Op
  | [], X => X
  | j :: js, X => advance P js (P j * X)

/-- Sum squared losses of the recorded steps, as an inequality of operators. -/
def selectedLoss (P : α → Op) (record : α → Bool) : List α → Op → Op
  | [], _ => 0
  | j :: js, X =>
    (if record j then gram ((1-P j)*X) else 0) + selectedLoss P record js (P j*X)

def hits (record : α → Bool) (xs : List α) : ℕ := (xs.filter record).length

theorem gram_projection_difference (P Z : Op) (hp : IsStarProjection P) :
    gram ((1-P)*Z) + gram (P*Z) = gram Z := by
  rw [gram_projected (1-P) Z hp.one_sub, gram_projected P Z hp, gram]
  noncomm_ring

theorem total_loss_telescopes (P : α → Op) (xs : List α) (X : Op)
    (hP : ∀ j ∈ xs, IsStarProjection (P j)) :
    selectedLoss P (fun _ => true) xs X + gram (advance P xs X) = gram X := by
  induction xs generalizing X with
  | nil => simp [selectedLoss, advance]
  | cons j js ih =>
    simp only [selectedLoss, advance, ite_true, add_assoc]
    rw [ih _ (fun i hi => hP i (List.mem_cons_of_mem _ hi))]
    exact gram_projection_difference (P j) X (hP j (by simp))

theorem two_hits_aux (P : α → Op) (f : α → Bool) (e : Op)
    (he : IsStarProjection e) (xs : List α)
    (hP : ∀ j ∈ xs, IsStarProjection (P j))
    (hcom : ∀ j ∈ xs, f j = false → Commute e (P j))
    (X acc : Op) (k : ℕ) (hcount : k + hits f xs ≤ 2) (hacc : 0 ≤ acc)
    (h0 : k = 0 → e * X = 0)
    (h1 : k = 1 → gram (e * X) ≤ acc)
    (h2 : k = 2 → gram (e * X) ≤ (2 : ℕ) • acc) :
    gram (e * advance P xs X) ≤ (2 : ℕ) • (acc + selectedLoss P f xs X) := by
  induction xs generalizing X acc k with
  | nil =>
    simp only [advance, selectedLoss, add_zero]
    have hn : k ≤ 2 := by simpa [hits] using hcount
    have hacc2 : 0 ≤ (2 : ℕ) • acc := nsmul_nonneg hacc _
    by_cases hz : k = 0
    · rw [h0 hz, gram_zero]
      exact hacc2
    by_cases ho : k = 1
    · exact (h1 ho).trans (by rw [two_nsmul]; exact le_add_of_nonneg_right hacc)
    exact h2 (by omega)
  | cons j js ih =>
    have hpj := hP j (by simp)
    have hpjs (i : α) (hi : i ∈ js) := hP i (List.mem_cons_of_mem _ hi)
    have hcjs (i : α) (hi : i ∈ js) := hcom i (List.mem_cons_of_mem _ hi)
    cases hj : f j with
    | false =>
      have hc := hcom j (by simp) hj
      have hstep : e * (P j * X) = P j * (e * X) := by
        rw [← mul_assoc, hc.eq, mul_assoc]
      have hGram : gram (e * (P j * X)) ≤ gram (e * X) := by
        rw [hstep]
        exact gram_projection_le (P j) (e * X) hpj
      have hLim : k + hits f js ≤ 2 := by simpa [hits, hj] using hcount
      have hFinish := ih hpjs hcjs (P j * X) acc k hLim hacc
        (fun hz => by rw [hstep, h0 hz, mul_zero])
        (fun ho => hGram.trans (h1 ho))
        (fun ht => hGram.trans (h2 ht))
      simpa [advance, selectedLoss, hj] using hFinish
    | true =>
      let D := (1-P j)*X
      have hStep : e*(P j*X) = e*X - e*D := by dsimp [D]; noncomm_ring
      have hd : gram (e*D) ≤ gram D := gram_projection_le e D he
      have hLim : (k+1) + hits f js ≤ 2 := by
        have h' : k + ((js.filter f).length+1) ≤ 2 := by simpa [hits, hj] using hcount
        change k+1+(js.filter f).length ≤ 2
        omega
      have hzero (hz : k+1=0) : e*(P j*X)=0 := by omega
      have hone (hh : k+1=1) : gram (e*(P j*X)) ≤ acc + gram D := by
        have hk : k=0 := by omega
        rw [hStep, h0 hk, zero_sub, gram_neg]
        exact hd.trans (le_add_of_nonneg_left hacc)
      have htwo (hh : k+1=2) : gram (e*(P j*X)) ≤ (2 : ℕ) • (acc + gram D) := by
        have hk : k=1 := by omega
        rw [hStep]
        exact (star_sub_sq_le_two (e*X) (e*D)).trans (nsmul_le_nsmul_right (add_le_add (h1 hk) hd) 2)
      have hFinish := ih hpjs hcjs (P j*X) (acc+gram D) (k+1) hLim
        (add_nonneg hacc (gram_nonneg D)) hzero hone htwo
      simpa [D, advance, selectedLoss, hj, add_assoc] using hFinish

/-- Exact sparse fine-layer disturbance: a projection violated by at most two later gates
has its output energy controlled by just those two lost pieces. -/
theorem two_hits_gram (P : α → Op) (f : α → Bool) (e : Op)
    (he : IsStarProjection e) (xs : List α)
    (hP : ∀ j ∈ xs, IsStarProjection (P j))
    (hcom : ∀ j ∈ xs, f j = false → Commute e (P j))
    (X : Op) (hcount : hits f xs ≤ 2) (hX : e*X=0) :
    gram (e * advance P xs X) ≤ (2 : ℕ) • selectedLoss P f xs X := by
  have h := two_hits_aux P f e he xs hP hcom X 0 0 (by simpa using hcount) le_rfl
    (fun _ => hX) (by omega) (by omega)
  simpa only [zero_add] using h

end Detectability.Internal.Energy

namespace Detectability.Internal.Energy

variable {I α β : Type*} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I ℂ

theorem selectedLoss_sum_le_two (P : α → Op) (f : β → α → Bool)
    (s : Finset β) (xs : List α) (X : Op)
    (hdegree : ∀ j ∈ xs, (∑ i ∈ s, if f i j then (1 : ℕ) else 0) ≤ 2) :
    (∑ i ∈ s, selectedLoss P (f i) xs X) ≤ (2 : ℕ) • selectedLoss P (fun _ => true) xs X := by
  induction xs generalizing X with
  | nil => simp [selectedLoss]
  | cons j js ih =>
    simp only [selectedLoss, ite_true, Finset.sum_add_distrib, nsmul_add]
    apply add_le_add
    · let G := gram ((1-P j)*X)
      have hEq : (∑ i ∈ s, if f i j then G else 0) =
          (∑ i ∈ s, if f i j then (1 : ℕ) else 0) • G := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp_all
      change (∑ i ∈ s, if f i j then G else 0) ≤ (2 : ℕ) • G
      rw [hEq]
      exact nsmul_le_nsmul_left (gram_nonneg _) (hdegree j (by simp))
    · exact ih (P j*X) fun i hi => hdegree i (List.mem_cons_of_mem _ hi)

/-- The fine two-layer energy estimate before adjoining the zero contributions from the
second layer. The overlap count is used in both directions, not a per-layer length bound. -/
theorem fine_energy_bound_on_first_layer (P : α → Op) (e : β → Op) (f : β → α → Bool)
    (s : Finset β) (xs : List α) (X : Op)
    (hP : ∀ j ∈ xs, IsStarProjection (P j))
    (he : ∀ i ∈ s, IsStarProjection (e i))
    (hcom : ∀ i ∈ s, ∀ j ∈ xs, f i j = false → Commute (e i) (P j))
    (hcount : ∀ i ∈ s, hits (f i) xs ≤ 2)
    (hdegree : ∀ j ∈ xs, (∑ i ∈ s, if f i j then (1 : ℕ) else 0) ≤ 2)
    (hX : ∀ i ∈ s, e i * X = 0) :
    (∑ i ∈ s, gram (e i * advance P xs X)) ≤ (4 : ℕ) • (gram X - gram (advance P xs X)) := by
  have hTel := total_loss_telescopes P xs X hP
  have hLoss : selectedLoss P (fun _ => true) xs X = gram X - gram (advance P xs X) :=
    eq_sub_of_add_eq hTel
  calc
    _ ≤ ∑ i ∈ s, (2 : ℕ) • selectedLoss P (f i) xs X := by
      apply Finset.sum_le_sum
      intro i hi
      exact two_hits_gram P (f i) (e i) (he i hi) xs hP (hcom i hi) X (hcount i hi) (hX i hi)
    _ = (2 : ℕ) • (∑ i ∈ s, selectedLoss P (f i) xs X) := by rw [Finset.smul_sum]
    _ ≤ (2 : ℕ) • ((2 : ℕ) • selectedLoss P (fun _ => true) xs X) :=
      nsmul_le_nsmul_right (selectedLoss_sum_le_two P f s xs X hdegree) _
    _ = _ := by rw [hLoss, ← mul_nsmul]

omit [DecidableEq I] in
theorem advance_mul_of_commute (P : α → Op) (xs : List α) (X B : Op)
    (hc : ∀ j ∈ xs, Commute B (P j)) :
    B * advance P xs X = advance P xs (B * X) := by
  induction xs generalizing X with
  | nil => rfl
  | cons j js ih =>
    simp only [advance]
    rw [ih _ (fun i hi => hc i (List.mem_cons_of_mem _ hi)), ← mul_assoc,
      (hc j (by simp)).eq, mul_assoc]

omit [DecidableEq I] in
theorem advance_fixed_by_gate (P : α → Op) (xs : List α) (X : Op) {j : α} (hj : j ∈ xs)
    (hp : IsStarProjection (P j)) (hc : ∀ i ∈ xs, Commute (P j) (P i)) :
    P j * advance P xs X = advance P xs X := by
  induction xs generalizing X with
  | nil => simp at hj
  | cons k ks ih =>
    simp only [advance]
    rcases List.mem_cons.mp hj with rfl | hk
    · rw [advance_mul_of_commute P ks (P j * X) (P j) (fun i hi => hc i (by simp [hi])),
        ← mul_assoc, show P j * P j = P j from hp.isIdempotentElem]
    · exact ih _ hk (fun i hi => hc i (by simp [hi]))

theorem second_layer_energy_zero (P : α → Op) (xs : List α) (X : Op)
    (hP : ∀ j ∈ xs, IsStarProjection (P j))
    (hc : ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j)) :
    ∀ j ∈ xs, gram ((1-P j) * advance P xs X) = 0 := by
  intro j hj
  rw [sub_mul, one_mul, advance_fixed_by_gate P xs X hj (hP j hj) (hc j hj), sub_self, gram_zero]

/-- The finite-chain application uses this strengthened Loewner-order form of the fine
estimate. The second-layer energy is explicitly zero, by its commuting projections. -/
theorem fine_energy_operator_bound (P : α → Op) (e : β → Op) (f : β → α → Bool)
    (s : Finset β) (xs : List α) (X : Op)
    (hP : ∀ j ∈ xs, IsStarProjection (P j))
    (he : ∀ i ∈ s, IsStarProjection (e i))
    (hcom : ∀ i ∈ s, ∀ j ∈ xs, f i j = false → Commute (e i) (P j))
    (hcc : ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j))
    (hcount : ∀ i ∈ s, hits (f i) xs ≤ 2)
    (hdegree : ∀ j ∈ xs, (∑ i ∈ s, if f i j then (1 : ℕ) else 0) ≤ 2)
    (hX : ∀ i ∈ s, e i * X = 0) :
    let Z := advance P xs X
    star Z * ((∑ i ∈ s, e i) + (xs.map fun j => 1-P j).sum) * Z
      ≤ (4 : ℕ) • (gram X - gram Z) := by
  dsimp only
  let Z := advance P xs X
  have hLeft : star Z * (∑ i ∈ s, e i) * Z = ∑ i ∈ s, gram (e i*Z) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i hi => (gram_projected (e i) Z (he i hi)).symm
  have hz (j : α) (hj : j ∈ xs) : star Z * (1-P j) * Z = 0 := by
    rw [← gram_projected (1-P j) Z (hP j hj).one_sub]
    exact second_layer_energy_zero P xs X hP hcc j hj
  have hRight : star Z * (xs.map fun j => 1-P j).sum * Z = 0 := by
    have hsum (ys : List α) (h : ∀ j ∈ ys, star Z * (1-P j) * Z = 0) :
        star Z * (ys.map fun j => 1-P j).sum * Z = 0 := by
      induction ys with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
        rw [h j (by simp), ih (fun i hi => h i (by simp [hi])), zero_add]
    exact hsum xs hz
  change star Z * ((∑ i ∈ s, e i) + (xs.map fun j => 1-P j).sum) * Z ≤
    (4 : ℕ) • (gram X - gram Z)
  rw [mul_add, add_mul, hLeft, hRight, add_zero]
  exact fine_energy_bound_on_first_layer P e f s xs X hP he hcom hcount hdegree hX

end Detectability.Internal.Energy

namespace Detectability.Internal.Transfer

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I ℂ

omit [DecidableEq I] in
theorem compressed_gram (D G : Op) (hG : IsStarProjection G) (hGD : G*D=G) :
    star (D-G)*(D-G) = star D*D-G := by
  have hd : star D * G = G := by
    simpa only [star_mul, hG.isSelfAdjoint.star_eq] using congrArg star hGD
  have hg2 : G*G=G := hG.isIdempotentElem
  rw [star_sub, hG.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, hd, hGD, hg2, sub_self, sub_zero]

/-- Fine energy loss and the original gap imply the cutoff for the
spectrum of the Gram matrix restricted to excited states. -/
theorem fine_compressed_gram_cap (D G H : Op) {γ : ℝ} (hγ : 0 < γ)
    (hG : IsStarProjection G) (hGD : G*D=G)
    (hgap : γ • (1-G) ≤ H)
    (hfine : star D * H * D ≤ (4 : ℝ) • (1-star D*D)) :
    0 ≤ star D*D-G ∧ ‖star D*D-G‖ ≤ 4/(4+γ) := by
  let A : Op := star D*D-G
  let K : Op := 1-G
  have hA : 0 ≤ A := by
    dsimp only [A]
    rw [← compressed_gram D G hG hGD]
    exact star_mul_self_nonneg _
  have hd : star D * G = G := by
    simpa only [star_mul, hG.isSelfAdjoint.star_eq] using congrArg star hGD
  have hreduce : star D * K * D = A := by
    dsimp [K,A]
    rw [mul_sub, mul_one, sub_mul, hd, hGD]
  have hstart := (star_left_conjugate_le_conjugate hgap D).trans hfine
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hreduce] at hstart
  have hb : (1 : Op)-star D*D = K-A := by dsimp [K,A]; abel
  rw [hb] at hstart
  change γ • A ≤ (4 : ℝ) • (K-A) at hstart
  rw [smul_sub (4 : ℝ) K A, le_sub_iff_add_le] at hstart
  have htotal : (4+γ : ℝ) • A ≤ (4 : ℝ) • K := by
    simpa only [add_smul, add_comm] using hstart
  have hp : 0 < (4+γ : ℝ) := by linarith
  have hs : A ≤ (4/(4+γ) : ℝ) • K := by
    have h := smul_le_smul_of_nonneg_left htotal (inv_nonneg.mpr hp.le)
    simpa only [inv_smul_smul₀ hp.ne', smul_smul, div_eq_mul_inv, mul_comm] using h
  have hh : 0 ≤ (4/(4+γ) : ℝ) := div_nonneg (by norm_num) hp.le
  refine ⟨hA, (CStarAlgebra.norm_le_iff_le_algebraMap A hh hA).mpr ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact hs.trans (smul_le_smul_of_nonneg_left (sub_le_self _ hG.nonneg) hh)

/-- The two Gram matrices that differ only on the ground space have
identical polynomial evaluations on the excited-space projection. -/
theorem polynomial_mul_of_reducing (A B K : Op) (p : ℝ[X])
    (hA : Commute A K) (hB : B*K = A*K) :
    (Polynomial.aeval A p) * K = (Polynomial.aeval B p) * K := by
  have hpow (n : ℕ) : B^n*K = A^n*K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ih, (hA.pow_left n).eq,
        ← mul_assoc B K, hB, mul_assoc, ← (hA.pow_left n).eq]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, mul_assoc, hpow n]

theorem compressed_cfc (A G : Op) (p : ℝ[X]) (hA : IsSelfAdjoint A)
    (hG : IsStarProjection G) (hAG : A*G=G) (hGA : G*A=G) :
    cfc p.eval A * (1-G) = cfc p.eval (A-G) * (1-G) := by
  have hAs : IsSelfAdjoint (A-G) := by
    show star (A-G)=A-G
    rw [star_sub, hA.star_eq, hG.isSelfAdjoint.star_eq]
  rw [cfc_polynomial p A hA, cfc_polynomial p (A-G) hAs]
  apply polynomial_mul_of_reducing
  · unfold Commute SemiconjBy
    rw [mul_sub, sub_mul, mul_one, one_mul, hAG, hGA]
  · have hz : G*(1-G)=0 := by rw [mul_sub, mul_one, show G*G=G from hG.isIdempotentElem, sub_self]
    rw [sub_mul, hz, sub_zero]

/-- The norm bound on the coarse pass acting on excited states gives
an operator lower bound for the coarse Hamiltonian itself. -/
theorem coarse_gap_of_compressed_norm (D G H : Op) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : IsStarProjection G) (hDG : D*G=G) (hGD : G*D=G)
    (hnorm : ‖D*(1-G)‖ ≤ δ)
    (hcoarse : (1 : Op)-star D*D ≤ (3 : ℕ) • H) :
    (1-δ^2 : ℝ) • (1-G) ≤ (3 : ℕ) • H := by
  let K : Op := 1-G
  let Z : Op := D*K
  have hK : IsStarProjection K := hG.one_sub
  have hz : Z = D-G := by dsimp [Z,K]; rw [mul_sub, mul_one, hDG]
  have hZK : Z*K=Z := by
    dsimp only [Z]
    rw [mul_assoc, show K*K=K from hK.isIdempotentElem]
  have hnormsq : ‖star Z*Z‖ ≤ δ^2 := by
    rw [CStarRing.norm_star_mul_self, pow_two]
    exact mul_le_mul hnorm hnorm (norm_nonneg _) hδ
  have leI := (CStarAlgebra.norm_le_iff_le_algebraMap (star Z*Z) (sq_nonneg δ)
    (star_mul_self_nonneg _)).mp hnormsq
  rw [Algebra.algebraMap_eq_smul_one] at leI
  have hKG : K*(star Z*Z)*K = star Z*Z := calc
    _ = (K*star Z)*(Z*K) := by simp only [mul_assoc]
    _ = star (Z*K)*(Z*K) := by rw [star_mul Z K, hK.isSelfAdjoint.star_eq]
    _ = _ := by rw [hZK]
  have hb := star_left_conjugate_le_conjugate leI K
  rw [hK.isSelfAdjoint.star_eq, hKG, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, show K*K=K from hK.isIdempotentElem, hz, compressed_gram D G hG hGD] at hb
  calc
    _ = K - (δ^2 : ℝ) • K := by rw [sub_smul, one_smul]
    _ ≤ K - (star D*D-G) := sub_le_sub_left hb _
    _ = (1 : Op)-star D*D := by dsimp [K]; abel
    _ ≤ _ := hcoarse

end Detectability.Internal.Transfer

namespace Detectability.Internal.Transfer

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Filters Detectability.Internal.Transfer

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Op" => Matrix I I ℂ

theorem gap_from_passes (q : ℕ) (D L R G H Hc : Op) {γ : ℝ} (hγ : 0 < γ)
    (hG : IsStarProjection G) (hL : IsStarProjection L) (hR : IsStarProjection R)
    (hDG : D*G=G) (hGD : G*D=G) (hLG : L*G=G) (hGL : G*L=G)
    (hRG : R*G=G) (hGR : G*R=G)
    (hgap : γ • (1-G) ≤ H)
    (hfine : star D * H * D ≤ (4 : ℝ) • (1-star D*D))
    (hcoarse : 1 - star (L*R)*(L*R) ≤ (3 : ℕ) • Hc)
    (hSand : L * cfc (windowFilter q (4/(4+γ))).eval (star D*D) * R = L*R) :
    (1 - ((normalizer q (4/(4+γ)))⁻¹)^2 : ℝ) • (1-G) ≤ (3 : ℕ) • Hc := by
  let h : ℝ := 4/(4+γ)
  let δ : ℝ := (normalizer q h)⁻¹
  let A : Op := star D*D
  let K : Op := 1-G
  let p := windowFilter q h
  have hh : 0 < h := div_pos (by norm_num) (by linarith)
  have hh' : h ≤ 1 := (div_le_iff₀ (by linarith : 0 < 4+γ)).mpr (by linarith)
  have hδ : 0 ≤ δ := inv_nonneg.mpr (normalizer_pos q hh hh').le
  have hsa : IsSelfAdjoint A := by
    show star (star D*D) = star D*D
    rw [star_mul, star_star]
  have hAG : A*G=G := by
    have hstar : star D * G = G := by
      simpa only [star_mul, hG.isSelfAdjoint.star_eq] using congrArg star hGD
    change (star D*D)*G=G
    rw [mul_assoc,hDG,hstar]
  have hGA : G*A=G := by
    simpa only [star_mul,hsa.star_eq,hG.isSelfAdjoint.star_eq] using congrArg star hAG
  have hpoly : cfc p.eval A * K = cfc p.eval (A-G) * K := compressed_cfc A G p hsa hG hAG hGA
  have hcap := fine_compressed_gram_cap D G H hγ hG hGD hgap hfine
  have hpsd : (A-G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hcap.1
  have hFilter : ‖cfc p.eval (A-G)‖ ≤ δ := windowFilter_operator_norm q hh hh' _ hpsd hcap.2
  have projNorm (X : Op) (hX : IsStarProjection X) : ‖X‖ ≤ 1 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap X zero_le_one hX.nonneg).mpr (by simpa using hX.le_one)
  have hFilterK : ‖cfc p.eval (A-G) * K‖ ≤ δ :=
    (norm_mul_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul hFilter (projNorm K hG.one_sub) (norm_nonneg _) hδ)
  have hKR : R*K=K*R := by
    dsimp only [K]
    rw [mul_sub, sub_mul, mul_one, one_mul, hRG,hGR]
  change L*cfc p.eval A*R=L*R at hSand
  have hfactor : (L*R)*K = L*(cfc p.eval (A-G)*K)*R := calc
    _ = (L*cfc p.eval A*R)*K := by rw [hSand]
    _ = L*(cfc p.eval A*(R*K)) := by simp only [mul_assoc]
    _ = L*(cfc p.eval A*(K*R)) := by rw [hKR]
    _ = L*(cfc p.eval A*K)*R := by simp only [mul_assoc]
    _ = _ := by rw [hpoly]
  have hnorm : ‖(L*R)*K‖ ≤ δ := by
    rw [hfactor]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
    have h := mul_le_mul (mul_le_mul (projNorm L hL) hFilterK (norm_nonneg _) zero_le_one)
      (projNorm R hR) (norm_nonneg _) (by positivity)
    simpa only [one_mul, mul_one] using h
  have hd1 : (L*R)*G=G := by rw [mul_assoc,hRG,hLG]
  have hd2 : G*(L*R)=G := by rw [← mul_assoc,hGL,hGR]
  exact coarse_gap_of_compressed_norm (L*R) G Hc hδ hG hd1 hd2 hnorm hcoarse

end Detectability.Internal.Transfer

end TruthMines.Core.OperatorTheory.ManyBody
