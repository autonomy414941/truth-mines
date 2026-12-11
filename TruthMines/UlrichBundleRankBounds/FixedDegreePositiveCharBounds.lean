import TruthMines.UlrichBundleRankBounds.KroneckerChernEngine

/-!
# Fixed-Degree Numerical Integral-Chow Bounds for Ulrich Chern Data

Pure-kernel `decide` certification of rank lower bounds for numerical integral-Chow Ulrich Chern
data `IntegralUlrichHypersurfaceChernData m D r` at degrees `D ∈ {2, 3, 5, 6}` via strict `SInt`
reduction and the integrality axiom `D · γ_j ∈ ℤ`. Scoped to the Ulrich numerical Chern-data
case of Buchweitz–Greuel–Schreyer Conjecture B (`D = 3, m ∈ {5, 6} ⟹ r ≥ 6 > 4`;
`D = 5, m ∈ {5, 6} ⟹ r ≥ 4`; `D = 2, m ∈ {1..8, 10}`; `D = 6, m ∈ {1..8, 13, 14}` with
`m ≥ 13 ⟹ r ≥ 72 > 64`). Both the geometric construction of `IntegralUlrichHypersurfaceChernData`
from an arbitrary Ulrich bundle and non-split ACM bundles without an Ulrich resolution lie
outside the formal proof.
-/

set_option autoImplicit false

namespace TruthMines.UlrichBundleRankBounds

/-! ## Strict `SInt` Evaluation Wrappers and Tail-Recursive Rank Coverage -/

def strictSInt (a : SInt) : SInt :=
  match a.1 with
  | false =>
      match a.2 with
      | 0 => (false, 0)
      | k + 1 => (false, k + 1)
  | true =>
      match a.2 with
      | 0 => (true, 0)
      | k + 1 => (true, k + 1)

theorem strictSInt_eq (a : SInt) : strictSInt a = a := by
  rcases a with ⟨b, n⟩
  cases b <;> cases n <;> rfl

def scalarVerifySumStrict (D j : ℕ) : ℕ → List ℕ → List SInt → SInt → SInt
  | _, _, [], acc => acc
  | i, c :: cs, p :: ps, acc =>
      let e := j - i
      let nd : SInt := (e % 2 == 1, D ^ e)
      let prod := sMul nd p
      let term : SInt := (prod.1, c * prod.2)
      let acc' := sAdd acc term
      match acc'.1, acc'.2 with
      | b, 0 => scalarVerifySumStrict D j (i + 1) cs ps (b, 0)
      | b, m + 1 => scalarVerifySumStrict D j (i + 1) cs ps (b, m + 1)
  | _, [], _ :: _, acc => acc

theorem scalarVerifySumStrict_eq (D j : ℕ) :
    ∀ (i : ℕ) (cs : List ℕ) (ps : List SInt) (acc : SInt),
      scalarVerifySumStrict D j i cs ps acc = scalarVerifySumLoop D j i cs ps acc := by
  intro i cs ps
  induction ps generalizing i cs with
  | nil => intro acc; cases cs <;> rfl
  | cons p psRest ih =>
      intro acc
      cases cs with
      | nil => rfl
      | cons c csRest =>
          dsimp only [scalarVerifySumStrict, scalarVerifySumLoop]
          set acc' := sAdd acc ((sMul ((j - i) % 2 == 1, D ^ (j - i)) p).1,
            c * (sMul ((j - i) % 2 == 1, D ^ (j - i)) p).2)
          rcases acc' with ⟨b, n⟩
          cases n <;> exact ih (i + 1) csRest _

def verifyScalarPowerSumsAuxStrict (D scaleP : ℕ) (Ps : List SInt) : ℕ → List SInt → Bool
  | _, [] => true
  | j, _ :: rest =>
      let row := pascalRow (j + 1)
      let init : SInt := (j % 2 == 0, scaleP)
      let diff := scalarVerifySumStrict D j 0 row (Ps.take (j + 1)) init
      (diff.2 == 0) && verifyScalarPowerSumsAuxStrict D scaleP Ps (j + 1) rest

theorem verifyScalarPowerSumsAuxStrict_eq (D scaleP : ℕ) (Ps : List SInt) :
    ∀ (j : ℕ) (rem : List SInt),
      verifyScalarPowerSumsAuxStrict D scaleP Ps j rem =
        verifyScalarPowerSumsAux D scaleP Ps j rem
  | _, [] => rfl
  | j, _ :: rest => by
      simp only [verifyScalarPowerSumsAuxStrict, verifyScalarPowerSumsAux,
        scalarVerifySumStrict_eq, verifyScalarPowerSumsAuxStrict_eq D scaleP Ps (j + 1) rest]

theorem verifyScalarPowerSumsAux_append (D scaleP : ℕ) (Ps : List SInt) :
    ∀ (j : ℕ) (a b : List SInt),
      verifyScalarPowerSumsAux D scaleP Ps j (a ++ b) =
        (verifyScalarPowerSumsAux D scaleP Ps j a &&
          verifyScalarPowerSumsAux D scaleP Ps (j + a.length) b)
  | _, [], _ => by simp [verifyScalarPowerSumsAux]
  | j, _ :: as, b => by
      simp only [List.cons_append, verifyScalarPowerSumsAux,
        verifyScalarPowerSumsAux_append D scaleP Ps (j + 1) as b,
        Bool.and_assoc, List.length_cons]
      have hlen : j + 1 + as.length = j + (as.length + 1) := by omega
      rw [hlen]

def scalarConvStrict (r : ℕ) : ℕ → List SInt → List SInt → SInt → SInt
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | i, p :: ps, c :: cs, acc =>
      let prod := sMul p c
      let acc' := sAdd acc (xor prod.1 (i % 2 == 0), r * prod.2)
      match acc'.1, acc'.2 with
      | b, 0 => scalarConvStrict r (i + 1) ps cs (b, 0)
      | b, m + 1 => scalarConvStrict r (i + 1) ps cs (b, m + 1)

theorem scalarConvStrict_eq (r : ℕ) :
    ∀ (i : ℕ) (ps cs : List SInt) (acc : SInt),
      scalarConvStrict r i ps cs acc = scalarConvLoop r i ps cs acc := by
  intro i ps
  induction ps generalizing i with
  | nil => intro cs acc; rfl
  | cons p psRest ih =>
      intro cs acc
      cases cs with
      | nil => rfl
      | cons c csRest =>
          dsimp only [scalarConvStrict, scalarConvLoop]
          set acc' := sAdd acc (xor (sMul p c).1 (i % 2 == 0), r * (sMul p c).2)
          rcases acc' with ⟨b, n⟩
          cases n <;> exact ih (i + 1) csRest _

def checkScalarStepStrict (PsTail : List SInt) (scaleP r : ℕ) : ℕ → ℕ → List SInt → Option SInt
  | 0, _, revCs => revCs.head?
  | rem + 1, k, revCs =>
      let raw := scalarConvStrict r 1 PsTail revCs sZero
      let denom := k * scaleP
      if raw.2 % denom == 0 then
        match raw.2 / denom with
        | 0 => checkScalarStepStrict PsTail scaleP r rem (k + 1) ((raw.1, 0) :: revCs)
        | q + 1 => checkScalarStepStrict PsTail scaleP r rem (k + 1) ((raw.1, q + 1) :: revCs)
      else none

theorem checkScalarStepStrict_eq (PsTail : List SInt) (scaleP r : ℕ) :
    ∀ (rem k : ℕ) (revCs : List SInt),
      checkScalarStepStrict PsTail scaleP r rem k revCs =
        checkScalarStepC PsTail scaleP r rem k revCs
  | 0, _, _ => rfl
  | rem + 1, k, revCs => by
      dsimp only [checkScalarStepStrict, checkScalarStepC]
      rw [scalarConvStrict_eq]
      set raw := scalarConvLoop r 1 PsTail revCs sZero
      by_cases hmod : (raw.2 % (k * scaleP) == 0) = true
      · simp only [hmod, ↓reduceIte]
        cases raw.2 / (k * scaleP) <;>
          exact checkScalarStepStrict_eq PsTail scaleP r rem (k + 1) _
      · simp [hmod]

def checkScalarCertStrict (D : ℕ) (Ps : List SInt) (scaleP r jWit scaleC : ℕ) : Bool :=
  decide (0 < jWit) &&
  decide (jWit < Ps.length) &&
  decide (0 < scaleC) &&
  match checkScalarStepStrict Ps.tail scaleP r jWit 1 [(false, scaleC)] with
  | some cFinal =>
      ((cFinal.2 != 0) && cFinal.1) ||
      (decide (r < jWit) && (cFinal.2 != 0)) ||
      ((D * cFinal.2) % scaleC != 0)
  | none => false

def checkScalarBatchStrict (D : ℕ) (Ps : List SInt) (scaleP : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | x :: xs =>
      if checkScalarCertStrict D Ps scaleP x.1 x.2.1 x.2.2 then
        checkScalarBatchStrict D Ps scaleP xs
      else false

theorem checkScalarBatchStrict_eq (D : ℕ) (Ps : List SInt) (scaleP : ℕ) :
    ∀ batch : List (ℕ × ℕ × ℕ),
      checkScalarBatchStrict D Ps scaleP batch = checkScalarBatch D Ps scaleP batch
  | [] => rfl
  | x :: xs => by
      simp only [checkScalarBatchStrict, checkScalarBatch, checkScalarCertStrict,
        checkScalarCert, checkScalarStepStrict_eq,
        checkScalarBatchStrict_eq D Ps scaleP xs]
      rfl

def coversSRange (batches : List (List (ℕ × ℕ × ℕ))) (jCap : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r, c + 1 =>
      if batches.any fun b => b.any fun x => (x.1 == r) && decide (x.2.1 ≤ jCap) then
        coversSRange batches jCap (r + 1) c
      else false

theorem coversSRange_sound {D : ℕ} {batches : List (List (ℕ × ℕ × ℕ))} {jCap : ℕ} :
    ∀ {lo cnt : ℕ},
    (∀ b ∈ batches, ∀ x ∈ b, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m D x.1)) →
    coversSRange batches jCap lo cnt = true →
    ∀ {m r : ℕ}, jCap < m → lo ≤ r → r < lo + cnt →
      IsEmpty (IntegralUlrichHypersurfaceChernData m D r)
  | _, 0, _, _, _, _, _, hlo, hhi => by omega
  | lo, cnt + 1, hsound, hcov, m, r, hjm, hlo, hhi => by
      dsimp only [coversSRange] at hcov
      split_ifs at hcov with hhit
      by_cases hrr : r = lo
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhit
        rcases hhit with ⟨b, hb_mem, x, hx_mem, hx_r, hx_j⟩
        rw [← hrr] at hx_r
        rw [← hx_r]
        exact hsound b hb_mem x hx_mem (Nat.lt_of_le_of_lt hx_j hjm)
      · exact coversSRange_sound hsound hcov hjm (by omega) (by omega)

def coversSBig (batches : List (List (ℕ × ℕ × ℕ))) (jCap B : ℕ) : Bool :=
  coversSRange batches jCap 1 (min (B - 1) 100) &&
  coversSRange batches jCap 101 (min (B - 101) 100) &&
  coversSRange batches jCap 201 (B - 201)

theorem rank_ge_of_coversSBig {D : ℕ} {batches : List (List (ℕ × ℕ × ℕ))} {jCap B : ℕ}
    (hB1 : 1 ≤ B) (hB301 : B ≤ 301)
    (hsound : ∀ b ∈ batches, ∀ x ∈ b, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m D x.1))
    (hcov : coversSBig batches jCap B = true)
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m D r)
    (hm : jCap + 1 ≤ m) (hr : 1 ≤ r) : B ≤ r := by
  by_contra hlt
  simp only [coversSBig, Bool.and_eq_true] at hcov
  rcases hcov with ⟨⟨hc1, hc2⟩, hc3⟩
  by_cases hr100 : r < 101
  · exact (coversSRange_sound hsound hc1 (by omega) hr (by omega)).false d
  · by_cases hr200 : r < 201
    · exact (coversSRange_sound hsound hc2 (by omega) (by omega) (by omega)).false d
    · exact (coversSRange_sound hsound hc3 (by omega) (by omega) (by omega)).false d

/-! ## Fixed-Degree Integral Chow Family `s2` (`D = 2`) -/
def s2ScaleP : ℕ := 16
def s2PChunk0 : List SInt := [
  (false, 16),
  (false, 8),
  (false, 0),
  (true, 4),
  (false, 0),
  (false, 8),
  (false, 0),
  (true, 34),
  (false, 0),
  (false, 248),
  (false, 0),
  (true, 0xacc),
  (false, 0),
  (false, 0xaaa8),
  (false, 0),
  (true, 0xe2f21)
]
def s2PChunk1 : List SInt := [
  (false, 0),
  (false, 0x186e798)
]
def s2STable : List SInt := (s2PChunk0 ++ s2PChunk1)
private theorem s2PChunk0_ok :
    verifyScalarPowerSumsAuxStrict 2 s2ScaleP s2STable 0 s2PChunk0 = true := by decide
private theorem s2PChunk1_ok :
    verifyScalarPowerSumsAuxStrict 2 s2ScaleP s2STable 16 s2PChunk1 = true := by decide
theorem s2STable_ok : verifyScalarPowerSums 2 s2ScaleP s2STable = true := by
  have hne : (!s2STable.isEmpty) = true := by decide
  have hsc : decide (0 < s2ScaleP) = true := by decide
  unfold verifyScalarPowerSums
  rw [hne, hsc]
  simp only [Bool.true_and]
  change verifyScalarPowerSumsAux 2 s2ScaleP s2STable 0 (s2PChunk0 ++ s2PChunk1) = true
  rw [verifyScalarPowerSumsAux_append]
  have hlen0 : 0 + s2PChunk0.length = 16 := by decide
  rw [hlen0]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s2PChunk0_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s2PChunk1_ok]
  rfl

def s2Batch0 : List (ℕ × ℕ × ℕ) := [
  (1, 2, 8),
  (2, 4, 8),
  (3, 2, 8),
  (4, 6, 2),
  (5, 2, 8),
  (6, 4, 8),
  (7, 2, 8),
  (8, 8, 1),
  (9, 2, 8),
  (10, 4, 8),
  (11, 2, 8),
  (12, 9, 2),
  (13, 2, 8),
  (14, 4, 8),
  (15, 2, 8)
]
theorem s2Batch0_ok : checkScalarBatch 2 s2STable s2ScaleP s2Batch0 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s2Batch1 : List (ℕ × ℕ × ℕ) := [
  (16, 12, 1),
  (17, 2, 8),
  (18, 4, 8),
  (19, 2, 8),
  (20, 12, 8),
  (21, 2, 8),
  (22, 4, 8),
  (23, 2, 8),
  (24, 13, 1),
  (25, 2, 8),
  (26, 4, 8),
  (27, 2, 8),
  (28, 12, 8),
  (29, 2, 8),
  (30, 4, 8)
]
theorem s2Batch1_ok : checkScalarBatch 2 s2STable s2ScaleP s2Batch1 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s2Batch2 : List (ℕ × ℕ × ℕ) := [
  (31, 2, 8),
  (32, 17, 1),
  (33, 2, 8),
  (34, 4, 8),
  (35, 2, 8),
  (36, 12, 8),
  (37, 2, 8),
  (38, 4, 8),
  (39, 2, 8)
]
theorem s2Batch2_ok : checkScalarBatch 2 s2STable s2ScaleP s2Batch2 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s2AllBatches : List (List (ℕ × ℕ × ℕ)) := [s2Batch0, s2Batch1, s2Batch2]
theorem s2AllBatches_sound :
    ∀ b ∈ s2AllBatches, ∀ x ∈ b, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m 2 x.1) := by
  intro b hb
  simp only [s2AllBatches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact checkScalarBatch_sound (by decide : 1 ≤ 2) s2STable_ok s2Batch0_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 2) s2STable_ok s2Batch1_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 2) s2STable_ok s2Batch2_ok

/-! ## Fixed-Degree Integral Chow Family `s3` (`D = 3`) -/
def s3ScaleP : ℕ := 27
def s3PChunk0 : List SInt := [
  (false, 27),
  (false, 27),
  (false, 9),
  (true, 27),
  (true, 27),
  (false, 117),
  (false, 189),
  (true, 0x453),
  (true, 0x97b),
  (false, 0x46c5),
  (false, 0xc2cd),
  (true, 0x6ed63),
  (true, 0x16e82b),
  (false, 0xf650b5),
  (false, 0x3b6849d),
  (true, 0x2e0f9ef3)
]
def s3PChunk1 : List SInt := [
  (true, 0xcb274cdb),
  (false, 0xb28251da5),
  (false, 0x375bff096d),
  (true, 0x365db6be783),
  (true, 0x12bbc44ab28b),
  (false, 0x1455778765395),
  (false, 0x7b5127ffc353d),
  (true, 0x9299831e175f13),
  (true, 0x3c9e53b532ed93b),
  (false, 0x4e546d796aefa285),
  (false, 0x2316945dcd48cb80d),
  (true, 0x30f7a681b4cb2db5a3),
  (true, 0x179f5ba45b07ccfd0eb),
  (false, 0x236889e8bd3d71c25a75),
  (false, 0x124d321b00cbd5d0b01dd),
  (true, 0x1d5316561c8232349f1b33)
]
def s3PChunk2 : List SInt := [
  (true, 0x102adfc6605e7615023a99b),
  (false, 0x1b9391abc3d3495f8736cb65),
  (false, 0x1027674669ae9fa12926082ad),
  (true, 0x1d39249d6de4552914bbdebfc3),
  (true, 0x12202440ab552cdb7361015734b),
  (false, 0x22a9e8ce017c1aa724f1af524555),
  (false, 0x16b1c691e045661084b040969aa7d),
  (true, 0x2dbf52fa7905864d3942b874fad353),
  (true, 0x1f86fd3f66bfc1a398c387c54c53dfb),
  (false, 0x42cfcd462768f2158b1f130428071845),
  (false, 0x3058a394cf877239c798588cd9625e94d),
  (true, 0x6b73a1dc8fea2f21c104758558dfcc85e3),
  (true, 0x5174e8e2ba1d0ff7aa397ed3235ab1819ab),
  (false, 0xbd762c9c52898a2a65cb0c861ab60d049435),
  (false, 0x9627af42518dfca19770cfe71e3595aa7af1d),
  (true, 0x16cc5412ff501fc9e9f7bdcffd2023475a80773)
]
def s3PChunk3 : List SInt := [
  (true, 0x12da9ad0ba673111033755b9918a50b03e48165b),
  (false, 0x2fc02ee07d77786e1aac85d59f143461ef2870925),
  (false, 0x29228a2634754166674c25768c7eb93d37d5046bed),
  (true, 0x6c6eefed97a1a2183d34d446ceba4337b4a5a0c8803),
  (true, 0x61257e8b8fbb9cdd76ff7f932e437377eba88674440b),
  (false, 0x10a1fe07f6822139077bb1e089fe4a54d6afda9d27c715),
  (false, 0xf797f69b14598ad86e37674096ffd20924937150448fbd),
  (true, 0x2bfdb45d3f771d310d783db14820578be8a5224146543793),
  (true, 0x2a71949a0d117d7b025f91ec09f984ec9b46800203c30b2bb),
  (false, 0x7d0bc79a602b743c7cf86b9a6a7f78cc5cbc689c4506ad1e05),
  (false, 0x7cf4d8e1c713676c9a8326917b353de14741fef4468e8538a8d),
  (true, 0x17d0f341e54bc21ec9e9e0e54840696f1e44517339fe2e0644623),
  (true, 0x189eabeb6d2399670ae145a61c52beeafa8f727f0fc3f52116726b)
]
def s3STable : List SInt := (s3PChunk0 ++ (s3PChunk1 ++ (s3PChunk2 ++ s3PChunk3)))
private theorem s3PChunk0_ok :
    verifyScalarPowerSumsAuxStrict 3 s3ScaleP s3STable 0 s3PChunk0 = true := by decide
private theorem s3PChunk1_ok :
    verifyScalarPowerSumsAuxStrict 3 s3ScaleP s3STable 16 s3PChunk1 = true := by decide
private theorem s3PChunk2_ok :
    verifyScalarPowerSumsAuxStrict 3 s3ScaleP s3STable 32 s3PChunk2 = true := by decide
private theorem s3PChunk3_ok :
    verifyScalarPowerSumsAuxStrict 3 s3ScaleP s3STable 48 s3PChunk3 = true := by decide
theorem s3STable_ok : verifyScalarPowerSums 3 s3ScaleP s3STable = true := by
  have hne : (!s3STable.isEmpty) = true := by decide
  have hsc : decide (0 < s3ScaleP) = true := by decide
  unfold verifyScalarPowerSums
  rw [hne, hsc]
  simp only [Bool.true_and]
  change verifyScalarPowerSumsAux 3 s3ScaleP s3STable 0 (s3PChunk0 ++ (s3PChunk1 ++ (s3PChunk2 ++ s3PChunk3))) = true
  rw [verifyScalarPowerSumsAux_append]
  rw [verifyScalarPowerSumsAux_append]
  rw [verifyScalarPowerSumsAux_append]
  have hlen0 : 0 + s3PChunk0.length = 16 := by decide
  rw [hlen0]
  have hlen1 : 16 + s3PChunk1.length = 32 := by decide
  rw [hlen1]
  have hlen2 : 32 + s3PChunk2.length = 48 := by decide
  rw [hlen2]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s3PChunk0_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s3PChunk1_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s3PChunk2_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s3PChunk3_ok]
  rfl

def s3Batch0 : List (ℕ × ℕ × ℕ) := [
  (1, 2, 3),
  (2, 4, 9),
  (3, 4, 1),
  (4, 4, 9),
  (5, 4, 9),
  (6, 8, 3),
  (7, 4, 9),
  (8, 4, 9),
  (9, 8, 1),
  (10, 4, 9),
  (11, 4, 9),
  (12, 12, 9),
  (13, 4, 9),
  (14, 4, 9),
  (15, 12, 9)
]
theorem s3Batch0_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch0 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch1 : List (ℕ × ℕ × ℕ) := [
  (16, 4, 9),
  (17, 4, 9),
  (18, 13, 1),
  (19, 4, 9),
  (20, 4, 9),
  (21, 12, 9),
  (22, 4, 9),
  (23, 4, 9),
  (24, 12, 9),
  (25, 4, 9),
  (26, 4, 9),
  (27, 17, 1),
  (28, 4, 9),
  (29, 4, 9),
  (30, 12, 9)
]
theorem s3Batch1_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch1 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch2 : List (ℕ × ℕ × ℕ) := [
  (31, 4, 9),
  (32, 4, 9),
  (33, 12, 9),
  (34, 4, 9),
  (35, 4, 9),
  (36, 21, 1),
  (37, 4, 9),
  (38, 4, 9),
  (39, 12, 9),
  (40, 4, 9),
  (41, 4, 9),
  (42, 12, 9),
  (43, 4, 9),
  (44, 4, 9),
  (45, 22, 1)
]
theorem s3Batch2_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch2 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch3 : List (ℕ × ℕ × ℕ) := [
  (46, 4, 9),
  (47, 4, 9),
  (48, 12, 9),
  (49, 4, 9),
  (50, 4, 9),
  (51, 12, 9),
  (52, 4, 9),
  (53, 4, 9),
  (54, 25, 1),
  (55, 4, 9),
  (56, 4, 9),
  (57, 12, 9),
  (58, 4, 9),
  (59, 4, 9),
  (60, 12, 9)
]
theorem s3Batch3_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch3 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch4 : List (ℕ × ℕ × ℕ) := [
  (61, 4, 9),
  (62, 4, 9),
  (63, 29, 3),
  (64, 4, 9),
  (65, 4, 9),
  (66, 12, 9),
  (67, 4, 9),
  (68, 4, 9),
  (69, 12, 9),
  (70, 4, 9),
  (71, 4, 9),
  (72, 30, 3),
  (73, 4, 9),
  (74, 4, 9),
  (75, 12, 9)
]
theorem s3Batch4_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch4 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch5 : List (ℕ × ℕ × ℕ) := [
  (76, 4, 9),
  (77, 4, 9),
  (78, 12, 9),
  (79, 4, 9),
  (80, 4, 9),
  (81, 31, 1),
  (82, 4, 9),
  (83, 4, 9),
  (84, 12, 9),
  (85, 4, 9),
  (86, 4, 9),
  (87, 12, 9),
  (88, 4, 9),
  (89, 4, 9),
  (90, 34, 3)
]
theorem s3Batch5_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch5 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch6 : List (ℕ × ℕ × ℕ) := [
  (91, 4, 9),
  (92, 4, 9),
  (93, 12, 9),
  (94, 4, 9),
  (95, 4, 9),
  (96, 12, 9),
  (97, 4, 9),
  (98, 4, 9),
  (99, 35, 3),
  (100, 4, 9),
  (101, 4, 9),
  (102, 12, 9),
  (103, 4, 9),
  (104, 4, 9),
  (105, 12, 9)
]
theorem s3Batch6_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch6 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch7 : List (ℕ × ℕ × ℕ) := [
  (106, 4, 9),
  (107, 4, 9),
  (108, 38, 1),
  (109, 4, 9),
  (110, 4, 9),
  (111, 12, 9),
  (112, 4, 9),
  (113, 4, 9),
  (114, 12, 9),
  (115, 4, 9),
  (116, 4, 9),
  (117, 38, 3),
  (118, 4, 9),
  (119, 4, 9),
  (120, 12, 9)
]
theorem s3Batch7_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch7 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch8 : List (ℕ × ℕ × ℕ) := [
  (121, 4, 9),
  (122, 4, 9),
  (123, 12, 9),
  (124, 4, 9),
  (125, 4, 9),
  (126, 39, 3),
  (127, 4, 9),
  (128, 4, 9),
  (129, 12, 9),
  (130, 4, 9),
  (131, 4, 9),
  (132, 12, 9),
  (133, 4, 9),
  (134, 4, 9),
  (135, 43, 1)
]
theorem s3Batch8_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch8 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch9 : List (ℕ × ℕ × ℕ) := [
  (136, 4, 9),
  (137, 4, 9),
  (138, 12, 9),
  (139, 4, 9),
  (140, 4, 9),
  (141, 12, 9),
  (142, 4, 9),
  (143, 4, 9),
  (144, 43, 3),
  (145, 4, 9),
  (146, 4, 9),
  (147, 12, 9),
  (148, 4, 9),
  (149, 4, 9),
  (150, 12, 9)
]
theorem s3Batch9_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch9 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch10 : List (ℕ × ℕ × ℕ) := [
  (151, 4, 9),
  (152, 4, 9),
  (153, 44, 3),
  (154, 4, 9),
  (155, 4, 9),
  (156, 12, 9),
  (157, 4, 9),
  (158, 4, 9),
  (159, 12, 9),
  (160, 4, 9),
  (161, 4, 9),
  (162, 47, 1),
  (163, 4, 9),
  (164, 4, 9),
  (165, 12, 9)
]
theorem s3Batch10_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch10 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch11 : List (ℕ × ℕ × ℕ) := [
  (166, 4, 9),
  (167, 4, 9),
  (168, 12, 9),
  (169, 4, 9),
  (170, 4, 9),
  (171, 47, 3),
  (172, 4, 9),
  (173, 4, 9),
  (174, 12, 9),
  (175, 4, 9),
  (176, 4, 9),
  (177, 12, 9),
  (178, 4, 9),
  (179, 4, 9),
  (180, 48, 9)
]
theorem s3Batch11_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch11 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch12 : List (ℕ × ℕ × ℕ) := [
  (181, 4, 9),
  (182, 4, 9),
  (183, 12, 9),
  (184, 4, 9),
  (185, 4, 9),
  (186, 12, 9),
  (187, 4, 9),
  (188, 4, 9),
  (189, 51, 1),
  (190, 4, 9),
  (191, 4, 9),
  (192, 12, 9),
  (193, 4, 9),
  (194, 4, 9),
  (195, 12, 9)
]
theorem s3Batch12_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch12 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch13 : List (ℕ × ℕ × ℕ) := [
  (196, 4, 9),
  (197, 4, 9),
  (198, 48, 9),
  (199, 4, 9),
  (200, 4, 9),
  (201, 12, 9),
  (202, 4, 9),
  (203, 4, 9),
  (204, 12, 9),
  (205, 4, 9),
  (206, 4, 9),
  (207, 48, 9),
  (208, 4, 9),
  (209, 4, 9),
  (210, 12, 9)
]
theorem s3Batch13_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch13 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch14 : List (ℕ × ℕ × ℕ) := [
  (211, 4, 9),
  (212, 4, 9),
  (213, 12, 9),
  (214, 4, 9),
  (215, 4, 9),
  (216, 55, 1),
  (217, 4, 9),
  (218, 4, 9),
  (219, 12, 9),
  (220, 4, 9),
  (221, 4, 9),
  (222, 12, 9),
  (223, 4, 9),
  (224, 4, 9),
  (225, 48, 9)
]
theorem s3Batch14_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch14 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch15 : List (ℕ × ℕ × ℕ) := [
  (226, 4, 9),
  (227, 4, 9),
  (228, 12, 9),
  (229, 4, 9),
  (230, 4, 9),
  (231, 12, 9),
  (232, 4, 9),
  (233, 4, 9),
  (234, 48, 9),
  (235, 4, 9),
  (236, 4, 9),
  (237, 12, 9),
  (238, 4, 9),
  (239, 4, 9),
  (240, 12, 9)
]
theorem s3Batch15_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch15 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch16 : List (ℕ × ℕ × ℕ) := [
  (241, 4, 9),
  (242, 4, 9),
  (243, 57, 1),
  (244, 4, 9),
  (245, 4, 9),
  (246, 12, 9),
  (247, 4, 9),
  (248, 4, 9),
  (249, 12, 9),
  (250, 4, 9),
  (251, 4, 9),
  (252, 48, 9),
  (253, 4, 9),
  (254, 4, 9),
  (255, 12, 9)
]
theorem s3Batch16_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch16 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch17 : List (ℕ × ℕ × ℕ) := [
  (256, 4, 9),
  (257, 4, 9),
  (258, 12, 9),
  (259, 4, 9),
  (260, 4, 9),
  (261, 48, 9),
  (262, 4, 9),
  (263, 4, 9),
  (264, 12, 9),
  (265, 4, 9),
  (266, 4, 9),
  (267, 12, 9),
  (268, 4, 9),
  (269, 4, 9),
  (270, 60, 1)
]
theorem s3Batch17_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch17 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch18 : List (ℕ × ℕ × ℕ) := [
  (271, 4, 9),
  (272, 4, 9),
  (273, 12, 9),
  (274, 4, 9),
  (275, 4, 9),
  (276, 12, 9),
  (277, 4, 9),
  (278, 4, 9),
  (279, 48, 9),
  (280, 4, 9),
  (281, 4, 9),
  (282, 12, 9),
  (283, 4, 9),
  (284, 4, 9),
  (285, 12, 9)
]
theorem s3Batch18_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch18 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3Batch19 : List (ℕ × ℕ × ℕ) := [
  (286, 4, 9),
  (287, 4, 9),
  (288, 48, 9),
  (289, 4, 9),
  (290, 4, 9),
  (291, 12, 9),
  (292, 4, 9),
  (293, 4, 9),
  (294, 12, 9),
  (295, 4, 9),
  (296, 4, 9)
]
theorem s3Batch19_ok : checkScalarBatch 3 s3STable s3ScaleP s3Batch19 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s3AllBatches : List (List (ℕ × ℕ × ℕ)) := [s3Batch0, s3Batch1, s3Batch2, s3Batch3, s3Batch4, s3Batch5, s3Batch6, s3Batch7, s3Batch8, s3Batch9, s3Batch10, s3Batch11, s3Batch12, s3Batch13, s3Batch14, s3Batch15, s3Batch16, s3Batch17, s3Batch18, s3Batch19]
theorem s3AllBatches_sound :
    ∀ b ∈ s3AllBatches, ∀ x ∈ b, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m 3 x.1) := by
  intro b hb
  simp only [s3AllBatches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch0_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch1_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch2_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch3_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch4_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch5_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch6_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch7_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch8_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch9_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch10_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch11_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch12_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch13_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch14_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch15_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch16_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch17_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch18_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 3) s3STable_ok s3Batch19_ok

/-! ## Fixed-Degree Integral Chow Family `s5` (`D = 5`) -/
def s5ScaleP : ℕ := 25
def s5PChunk0 : List SInt := [
  (false, 25),
  (false, 50),
  (false, 50),
  (true, 100),
  (true, 370),
  (false, 0x44c),
  (false, 0x1b26),
  (true, 0x6e8c),
  (true, 0x3bf92),
  (false, 0x13883c),
  (false, 0xd57136),
  (true, 0x54debbc),
  (true, 0x45ada742),
  (false, 0x20bc1a20c),
  (false, 0x1f5e2cbe06),
  (true, 0x1100addc26c)
]
def s5PChunk1 : List SInt := [
  (true, 0x129f4700f0f2),
  (false, 0xb708d1f2d0dc),
  (false, 0xe188850b6a5d6),
  (true, 0x9ad8364b80d21c),
  (true, 0xd3ffc972d7f43a2),
  (false, 0xa0dfa46c68b2f6ac),
  (false, 0xf247815d89c283ca6),
  (true, 0xc95c6bf7dadfa742cc),
  (true, 0x14ad2b0766a2e2707f52),
  (false, 0x12adc015b8cf58fe1037c),
  (false, 0x213ec791c252629c67d276),
  (true, 0x206f8f3c49f4f480a3f447c),
  (true, 0x3e2be8a987cde6d20fac1402),
  (false, 0x4126a3d8b454ec290cf69c74c),
  (false, 0x85cc664b367a7d0bcf81227746),
  (true, 0x95e14d1c30f0cb2b4fb7c68872c)
]
def s5PChunk2 : List SInt := [
  (true, 0x1485304bd8c0017ada15b60ab71b2),
  (false, 0x18783c7e1e84286d2cf70c98b7121c),
  (false, 0x38f3f44a205741e594cd15d5b603b16),
  (true, 0x4807c40881bde911b1a06cb42fd3badc),
  (true, 0xb1830080e068639508a375131d3710862),
  (false, 0xed5581474aed30847871e5be59bd11b3ec),
  (false, 0x2696152be5b4f1b7d76faddca8d97f182de6),
  (true, 0x3660efcbfd267a915854f29b44d72d46a8f8c),
  (true, 0x94e6a78e5872a30456f41b337d7e87d0e84812),
  (false, 0xdc9a874a8555e7c52f55f6c5ebcfff59b117cbc),
  (false, 0x27a43f42dfbf8e39d86f9696150754913a1005fb6),
  (true, 0x3d9882cc7af9535bf9d74fa031c5a48a4593ffb53c),
  (true, 0xb987803e0b9015a2f9171dbb6166488d85d90d5a0c2),
  (false, 0x12dafcde029742b52dc0ef686e6c3e1bab10cb1ed3c8c),
  (false, 0x3b5ffc015647357432e3f0f0bceb8750e47751e31de086),
  (true, 0x64d700fbf00f21180be386d9a07e370cecdef33af7edbec)
]
def s5PChunk3 : List SInt := [
  (true, 0x14b58bdc8f8efb8d2fc6e4f4109446019c979b320a7c68272),
  (false, 0x24ab10b27a892ff0552cb42e3283f6794249fdb167c9cac35c),
  (false, 0x7d81de6ae6f154bd13bfbec69c69eb993219603e002b454c056),
  (true, 0xe74c14aa2fcbd2818ee3360b85dfdc8aff1d6c158a36d51cb39c),
  (true, 0x33758c951930c3342db3154a81fc2b303eed3dbc860930e6015d22),
  (false, 0x628d9215a522d29f9b6514970a181fd6460dfc1f750d90f930ee12c),
  (false, 0x16c4fb836af34261b4558c09cf888a1bdbbbae726ce98c32096f80f26),
  (true, 0x2d40bfc6369bb73f141d4e3117964946198983ffc1e0e498f25786ec4c),
  (true, 0xad7a4e856d7211d1106a973a90497b14108c619f4af54102e9d6775a0d2),
  (false, 0x1655058d5229ef01b7bd9374a4f2542b339a8f3f9f17d353bfa7dacad65fc),
  (false, 0x58ab02f5243e2bbec9407ce6f0874d1937fbcf992be2be7391cb631e59dcf6),
  (true, 0xbd09d8f59ff05e1bb2f0cf693849c33e551d55cb1aa162bba130446761435fc),
  (true, 0x30871da232262c705bc7e556e8607f63579ffafd16f7878ef3512019444abbd82)
]
def s5STable : List SInt := (s5PChunk0 ++ (s5PChunk1 ++ (s5PChunk2 ++ s5PChunk3)))
private theorem s5PChunk0_ok :
    verifyScalarPowerSumsAuxStrict 5 s5ScaleP s5STable 0 s5PChunk0 = true := by decide
private theorem s5PChunk1_ok :
    verifyScalarPowerSumsAuxStrict 5 s5ScaleP s5STable 16 s5PChunk1 = true := by decide
private theorem s5PChunk2_ok :
    verifyScalarPowerSumsAuxStrict 5 s5ScaleP s5STable 32 s5PChunk2 = true := by decide
private theorem s5PChunk3_ok :
    verifyScalarPowerSumsAuxStrict 5 s5ScaleP s5STable 48 s5PChunk3 = true := by decide
theorem s5STable_ok : verifyScalarPowerSums 5 s5ScaleP s5STable = true := by
  have hne : (!s5STable.isEmpty) = true := by decide
  have hsc : decide (0 < s5ScaleP) = true := by decide
  unfold verifyScalarPowerSums
  rw [hne, hsc]
  simp only [Bool.true_and]
  change verifyScalarPowerSumsAux 5 s5ScaleP s5STable 0 (s5PChunk0 ++ (s5PChunk1 ++ (s5PChunk2 ++ s5PChunk3))) = true
  rw [verifyScalarPowerSumsAux_append]
  rw [verifyScalarPowerSumsAux_append]
  rw [verifyScalarPowerSumsAux_append]
  have hlen0 : 0 + s5PChunk0.length = 16 := by decide
  rw [hlen0]
  have hlen1 : 16 + s5PChunk1.length = 32 := by decide
  rw [hlen1]
  have hlen2 : 32 + s5PChunk2.length = 48 := by decide
  rw [hlen2]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s5PChunk0_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s5PChunk1_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s5PChunk2_ok]
  rw [← verifyScalarPowerSumsAuxStrict_eq, s5PChunk3_ok]
  rfl

def s5Batch0 : List (ℕ × ℕ × ℕ) := [
  (1, 2, 1),
  (2, 4, 5),
  (3, 4, 5),
  (4, 6, 5),
  (5, 6, 1),
  (6, 8, 25),
  (7, 8, 25),
  (8, 8, 25),
  (9, 8, 25),
  (10, 9, 1),
  (11, 8, 25),
  (12, 8, 25),
  (13, 8, 25),
  (14, 8, 25),
  (15, 12, 1)
]
theorem s5Batch0_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch0 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch1 : List (ℕ × ℕ × ℕ) := [
  (16, 8, 25),
  (17, 8, 25),
  (18, 8, 25),
  (19, 8, 25),
  (20, 16, 1),
  (21, 8, 25),
  (22, 8, 25),
  (23, 8, 25),
  (24, 8, 25),
  (25, 17, 1),
  (26, 8, 25),
  (27, 8, 25),
  (28, 8, 25),
  (29, 8, 25),
  (30, 20, 5)
]
theorem s5Batch1_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch1 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch2 : List (ℕ × ℕ × ℕ) := [
  (31, 8, 25),
  (32, 8, 25),
  (33, 8, 25),
  (34, 8, 25),
  (35, 21, 5),
  (36, 8, 25),
  (37, 8, 25),
  (38, 8, 25),
  (39, 8, 25),
  (40, 22, 5),
  (41, 8, 25),
  (42, 8, 25),
  (43, 8, 25),
  (44, 8, 25),
  (45, 25, 5)
]
theorem s5Batch2_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch2 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch3 : List (ℕ × ℕ × ℕ) := [
  (46, 8, 25),
  (47, 8, 25),
  (48, 8, 25),
  (49, 8, 25),
  (50, 25, 1),
  (51, 8, 25),
  (52, 8, 25),
  (53, 8, 25),
  (54, 8, 25),
  (55, 26, 5),
  (56, 8, 25),
  (57, 8, 25),
  (58, 8, 25),
  (59, 8, 25),
  (60, 29, 5)
]
theorem s5Batch3_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch3 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch4 : List (ℕ × ℕ × ℕ) := [
  (61, 8, 25),
  (62, 8, 25),
  (63, 8, 25),
  (64, 8, 25),
  (65, 30, 5),
  (66, 8, 25),
  (67, 8, 25),
  (68, 8, 25),
  (69, 8, 25),
  (70, 33, 5),
  (71, 8, 25),
  (72, 8, 25),
  (73, 8, 25),
  (74, 8, 25),
  (75, 34, 1)
]
theorem s5Batch4_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch4 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch5 : List (ℕ × ℕ × ℕ) := [
  (76, 8, 25),
  (77, 8, 25),
  (78, 8, 25),
  (79, 8, 25),
  (80, 34, 5),
  (81, 8, 25),
  (82, 8, 25),
  (83, 8, 25),
  (84, 8, 25),
  (85, 34, 5),
  (86, 8, 25),
  (87, 8, 25),
  (88, 8, 25),
  (89, 8, 25),
  (90, 35, 5)
]
theorem s5Batch5_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch5 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch6 : List (ℕ × ℕ × ℕ) := [
  (91, 8, 25),
  (92, 8, 25),
  (93, 8, 25),
  (94, 8, 25),
  (95, 38, 5),
  (96, 8, 25),
  (97, 8, 25),
  (98, 8, 25),
  (99, 8, 25),
  (100, 38, 1),
  (101, 8, 25),
  (102, 8, 25),
  (103, 8, 25),
  (104, 8, 25),
  (105, 39, 5)
]
theorem s5Batch6_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch6 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch7 : List (ℕ × ℕ × ℕ) := [
  (106, 8, 25),
  (107, 8, 25),
  (108, 8, 25),
  (109, 8, 25),
  (110, 40, 25),
  (111, 8, 25),
  (112, 8, 25),
  (113, 8, 25),
  (114, 8, 25),
  (115, 40, 25),
  (116, 8, 25),
  (117, 8, 25),
  (118, 8, 25),
  (119, 8, 25),
  (120, 40, 25)
]
theorem s5Batch7_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch7 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch8 : List (ℕ × ℕ × ℕ) := [
  (121, 8, 25),
  (122, 8, 25),
  (123, 8, 25),
  (124, 8, 25),
  (125, 43, 1),
  (126, 8, 25),
  (127, 8, 25),
  (128, 8, 25),
  (129, 8, 25),
  (130, 40, 25),
  (131, 8, 25),
  (132, 8, 25),
  (133, 8, 25),
  (134, 8, 25),
  (135, 40, 25)
]
theorem s5Batch8_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch8 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch9 : List (ℕ × ℕ × ℕ) := [
  (136, 8, 25),
  (137, 8, 25),
  (138, 8, 25),
  (139, 8, 25),
  (140, 40, 25),
  (141, 8, 25),
  (142, 8, 25),
  (143, 8, 25),
  (144, 8, 25),
  (145, 40, 25),
  (146, 8, 25),
  (147, 8, 25),
  (148, 8, 25),
  (149, 8, 25),
  (150, 47, 1)
]
theorem s5Batch9_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch9 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch10 : List (ℕ × ℕ × ℕ) := [
  (151, 8, 25),
  (152, 8, 25),
  (153, 8, 25),
  (154, 8, 25),
  (155, 40, 25),
  (156, 8, 25),
  (157, 8, 25),
  (158, 8, 25),
  (159, 8, 25),
  (160, 40, 25),
  (161, 8, 25),
  (162, 8, 25),
  (163, 8, 25),
  (164, 8, 25),
  (165, 40, 25)
]
theorem s5Batch10_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch10 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch11 : List (ℕ × ℕ × ℕ) := [
  (166, 8, 25),
  (167, 8, 25),
  (168, 8, 25),
  (169, 8, 25),
  (170, 40, 25),
  (171, 8, 25),
  (172, 8, 25),
  (173, 8, 25),
  (174, 8, 25),
  (175, 52, 1),
  (176, 8, 25),
  (177, 8, 25),
  (178, 8, 25),
  (179, 8, 25),
  (180, 40, 25)
]
theorem s5Batch11_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch11 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch12 : List (ℕ × ℕ × ℕ) := [
  (181, 8, 25),
  (182, 8, 25),
  (183, 8, 25),
  (184, 8, 25),
  (185, 40, 25),
  (186, 8, 25),
  (187, 8, 25),
  (188, 8, 25),
  (189, 8, 25),
  (190, 40, 25),
  (191, 8, 25),
  (192, 8, 25),
  (193, 8, 25),
  (194, 8, 25),
  (195, 40, 25)
]
theorem s5Batch12_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch12 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch13 : List (ℕ × ℕ × ℕ) := [
  (196, 8, 25),
  (197, 8, 25),
  (198, 8, 25),
  (199, 8, 25),
  (200, 56, 1),
  (201, 8, 25),
  (202, 8, 25),
  (203, 8, 25),
  (204, 8, 25),
  (205, 40, 25),
  (206, 8, 25),
  (207, 8, 25),
  (208, 8, 25),
  (209, 8, 25),
  (210, 40, 25)
]
theorem s5Batch13_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch13 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch14 : List (ℕ × ℕ × ℕ) := [
  (211, 8, 25),
  (212, 8, 25),
  (213, 8, 25),
  (214, 8, 25),
  (215, 40, 25),
  (216, 8, 25),
  (217, 8, 25),
  (218, 8, 25),
  (219, 8, 25),
  (220, 40, 25),
  (221, 8, 25),
  (222, 8, 25),
  (223, 8, 25),
  (224, 8, 25),
  (225, 60, 1)
]
theorem s5Batch14_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch14 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch15 : List (ℕ × ℕ × ℕ) := [
  (226, 8, 25),
  (227, 8, 25),
  (228, 8, 25),
  (229, 8, 25),
  (230, 40, 25),
  (231, 8, 25),
  (232, 8, 25),
  (233, 8, 25),
  (234, 8, 25),
  (235, 40, 25),
  (236, 8, 25),
  (237, 8, 25),
  (238, 8, 25),
  (239, 8, 25),
  (240, 40, 25)
]
theorem s5Batch15_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch15 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5Batch16 : List (ℕ × ℕ × ℕ) := [
  (241, 8, 25),
  (242, 8, 25),
  (243, 8, 25),
  (244, 8, 25),
  (245, 40, 25),
  (246, 8, 25),
  (247, 8, 25),
  (248, 8, 25),
  (249, 8, 25)
]
theorem s5Batch16_ok : checkScalarBatch 5 s5STable s5ScaleP s5Batch16 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s5AllBatches : List (List (ℕ × ℕ × ℕ)) := [s5Batch0, s5Batch1, s5Batch2, s5Batch3, s5Batch4, s5Batch5, s5Batch6, s5Batch7, s5Batch8, s5Batch9, s5Batch10, s5Batch11, s5Batch12, s5Batch13, s5Batch14, s5Batch15, s5Batch16]
theorem s5AllBatches_sound :
    ∀ b ∈ s5AllBatches, ∀ x ∈ b, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m 5 x.1) := by
  intro b hb
  simp only [s5AllBatches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch0_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch1_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch2_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch3_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch4_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch5_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch6_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch7_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch8_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch9_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch10_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch11_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch12_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch13_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch14_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch15_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 5) s5STable_ok s5Batch16_ok

/-! ## Fixed-Degree Integral Chow Family `s6` (`D = 6`) -/
def s6ScaleP : ℕ := 72
def s6PChunk0 : List SInt := [
  (false, 72),
  (false, 180),
  (false, 240),
  (true, 450),
  (true, 0x990),
  (false, 0x1af4),
  (false, 0xfff0),
  (true, 0x3e049),
  (true, 0x32c290),
  (false, 0xfc222c),
  (false, 0x103fcef0),
  (true, 0x62920146),
  (true, 0x7a3332b90)
]
def s6STable : List SInt := s6PChunk0
private theorem s6PChunk0_ok :
    verifyScalarPowerSumsAuxStrict 6 s6ScaleP s6STable 0 s6PChunk0 = true := by decide
theorem s6STable_ok : verifyScalarPowerSums 6 s6ScaleP s6STable = true := by
  have hne : (!s6STable.isEmpty) = true := by decide
  have hsc : decide (0 < s6ScaleP) = true := by decide
  unfold verifyScalarPowerSums
  rw [hne, hsc]
  simpa [s6STable, verifyScalarPowerSumsAuxStrict_eq] using s6PChunk0_ok

def s6Batch0 : List (ℕ × ℕ × ℕ) := [
  (1, 2, 24),
  (2, 4, 72),
  (3, 2, 8),
  (4, 4, 9),
  (5, 2, 24),
  (6, 4, 8),
  (7, 2, 24),
  (8, 4, 9),
  (9, 2, 8),
  (10, 4, 72),
  (11, 2, 24),
  (12, 12, 72),
  (13, 2, 24),
  (14, 4, 72),
  (15, 2, 8),
  (16, 4, 9),
  (17, 2, 24),
  (18, 4, 8),
  (19, 2, 24),
  (20, 4, 9)
]
theorem s6Batch0_ok : checkScalarBatch 6 s6STable s6ScaleP s6Batch0 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s6Batch1 : List (ℕ × ℕ × ℕ) := [
  (21, 2, 8),
  (22, 4, 72),
  (23, 2, 24),
  (24, 12, 9),
  (25, 2, 24),
  (26, 4, 72),
  (27, 2, 8),
  (28, 4, 9),
  (29, 2, 24),
  (30, 4, 8),
  (31, 2, 24),
  (32, 4, 9),
  (33, 2, 8),
  (34, 4, 72),
  (35, 2, 24),
  (36, 12, 8),
  (37, 2, 24),
  (38, 4, 72),
  (39, 2, 8),
  (40, 4, 9)
]
theorem s6Batch1_ok : checkScalarBatch 6 s6STable s6ScaleP s6Batch1 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s6Batch2 : List (ℕ × ℕ × ℕ) := [
  (41, 2, 24),
  (42, 4, 8),
  (43, 2, 24),
  (44, 4, 9),
  (45, 2, 8),
  (46, 4, 72),
  (47, 2, 24),
  (48, 12, 9),
  (49, 2, 24),
  (50, 4, 72),
  (51, 2, 8),
  (52, 4, 9),
  (53, 2, 24),
  (54, 4, 8),
  (55, 2, 24),
  (56, 4, 9),
  (57, 2, 8),
  (58, 4, 72),
  (59, 2, 24),
  (60, 12, 72)
]
theorem s6Batch2_ok : checkScalarBatch 6 s6STable s6ScaleP s6Batch2 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s6Batch3 : List (ℕ × ℕ × ℕ) := [
  (61, 2, 24),
  (62, 4, 72),
  (63, 2, 8),
  (64, 4, 9),
  (65, 2, 24),
  (66, 4, 8),
  (67, 2, 24),
  (68, 4, 9),
  (69, 2, 8),
  (70, 4, 72),
  (71, 2, 24)
]
theorem s6Batch3_ok : checkScalarBatch 6 s6STable s6ScaleP s6Batch3 = true := by
  rw [← checkScalarBatchStrict_eq]
  decide
def s6AllBatches : List (List (ℕ × ℕ × ℕ)) := [s6Batch0, s6Batch1, s6Batch2, s6Batch3]
theorem s6AllBatches_sound :
    ∀ b ∈ s6AllBatches, ∀ x ∈ b, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m 6 x.1) := by
  intro b hb
  simp only [s6AllBatches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact checkScalarBatch_sound (by decide : 1 ≤ 6) s6STable_ok s6Batch0_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 6) s6STable_ok s6Batch1_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 6) s6STable_ok s6Batch2_ok
  · exact checkScalarBatch_sound (by decide : 1 ≤ 6) s6STable_ok s6Batch3_ok

theorem ulrich_quadric_rank_ge_2_of_dim_ge_3
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 2 r)
    (hm : 3 ≤ m) (hr : 1 ≤ r) : 2 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 2) (by decide : 2 ≤ 301) s2AllBatches_sound
    (by decide : coversSBig s2AllBatches 2 2 = true) d hm hr

theorem ulrich_quadric_rank_ge_4_of_dim_ge_5
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 2 r)
    (hm : 5 ≤ m) (hr : 1 ≤ r) : 4 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 4) (by decide : 4 ≤ 301) s2AllBatches_sound
    (by decide : coversSBig s2AllBatches 4 4 = true) d hm hr

theorem ulrich_quadric_rank_ge_8_of_dim_ge_7
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 2 r)
    (hm : 7 ≤ m) (hr : 1 ≤ r) : 8 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 8) (by decide : 8 ≤ 301) s2AllBatches_sound
    (by decide : coversSBig s2AllBatches 6 8 = true) d hm hr

theorem ulrich_quadric_rank_ge_16_of_dim_ge_10
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 2 r)
    (hm : 10 ≤ m) (hr : 1 ≤ r) : 16 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 16) (by decide : 16 ≤ 301) s2AllBatches_sound
    (by decide : coversSBig s2AllBatches 9 16 = true) d hm hr

theorem ulrich_quadric_rank_ge_32_of_dim_ge_14
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 2 r)
    (hm : 14 ≤ m) (hr : 1 ≤ r) : 32 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 32) (by decide : 32 ≤ 301) s2AllBatches_sound
    (by decide : coversSBig s2AllBatches 13 32 = true) d hm hr

theorem ulrich_quadric_rank_ge_40_of_dim_ge_18
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 2 r)
    (hm : 18 ≤ m) (hr : 1 ≤ r) : 40 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 40) (by decide : 40 ≤ 301) s2AllBatches_sound
    (by decide : coversSBig s2AllBatches 17 40 = true) d hm hr

theorem ulrich_cubic_rank_ge_2_of_dim_ge_3
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 3 ≤ m) (hr : 1 ≤ r) : 2 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 2) (by decide : 2 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 2 2 = true) d hm hr

theorem ulrich_cubic_rank_ge_6_of_dim_ge_5
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 5 ≤ m) (hr : 1 ≤ r) : 6 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 6) (by decide : 6 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 4 6 = true) d hm hr

theorem ulrich_cubic_rank_ge_12_of_dim_ge_9
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 9 ≤ m) (hr : 1 ≤ r) : 12 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 12) (by decide : 12 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 8 12 = true) d hm hr

theorem ulrich_cubic_rank_ge_27_of_dim_ge_14
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 14 ≤ m) (hr : 1 ≤ r) : 27 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 27) (by decide : 27 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 13 27 = true) d hm hr

theorem ulrich_cubic_rank_ge_45_of_dim_ge_22
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 22 ≤ m) (hr : 1 ≤ r) : 45 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 45) (by decide : 45 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 21 45 = true) d hm hr

theorem ulrich_cubic_rank_ge_90_of_dim_ge_32
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 32 ≤ m) (hr : 1 ≤ r) : 90 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 90) (by decide : 90 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 31 90 = true) d hm hr

theorem ulrich_cubic_rank_ge_135_of_dim_ge_40
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 40 ≤ m) (hr : 1 ≤ r) : 135 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 135) (by decide : 135 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 39 135 = true) d hm hr

theorem ulrich_cubic_rank_ge_216_of_dim_ge_52
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 52 ≤ m) (hr : 1 ≤ r) : 216 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 216) (by decide : 216 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 51 216 = true) d hm hr

theorem ulrich_cubic_rank_ge_297_of_dim_ge_61
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 3 r)
    (hm : 61 ≤ m) (hr : 1 ≤ r) : 297 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 297) (by decide : 297 ≤ 301) s3AllBatches_sound
    (by decide : coversSBig s3AllBatches 60 297 = true) d hm hr

theorem ulrich_quintic_rank_ge_2_of_dim_ge_3
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 3 ≤ m) (hr : 1 ≤ r) : 2 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 2) (by decide : 2 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 2 2 = true) d hm hr

theorem ulrich_quintic_rank_ge_4_of_dim_ge_5
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 5 ≤ m) (hr : 1 ≤ r) : 4 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 4) (by decide : 4 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 4 4 = true) d hm hr

theorem ulrich_quintic_rank_ge_15_of_dim_ge_10
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 10 ≤ m) (hr : 1 ≤ r) : 15 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 15) (by decide : 15 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 9 15 = true) d hm hr

theorem ulrich_quintic_rank_ge_40_of_dim_ge_22
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 22 ≤ m) (hr : 1 ≤ r) : 40 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 40) (by decide : 40 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 21 40 = true) d hm hr

theorem ulrich_quintic_rank_ge_70_of_dim_ge_31
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 31 ≤ m) (hr : 1 ≤ r) : 70 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 70) (by decide : 70 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 30 70 = true) d hm hr

theorem ulrich_quintic_rank_ge_125_of_dim_ge_41
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 41 ≤ m) (hr : 1 ≤ r) : 125 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 125) (by decide : 125 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 40 125 = true) d hm hr

theorem ulrich_quintic_rank_ge_175_of_dim_ge_48
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 48 ≤ m) (hr : 1 ≤ r) : 175 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 175) (by decide : 175 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 47 175 = true) d hm hr

theorem ulrich_quintic_rank_ge_250_of_dim_ge_61
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 5 r)
    (hm : 61 ≤ m) (hr : 1 ≤ r) : 250 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 250) (by decide : 250 ≤ 301) s5AllBatches_sound
    (by decide : coversSBig s5AllBatches 60 250 = true) d hm hr

theorem ulrich_sextic_rank_ge_2_of_dim_ge_3
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 6 r)
    (hm : 3 ≤ m) (hr : 1 ≤ r) : 2 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 2) (by decide : 2 ≤ 301) s6AllBatches_sound
    (by decide : coversSBig s6AllBatches 2 2 = true) d hm hr

theorem ulrich_sextic_rank_ge_12_of_dim_ge_5
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 6 r)
    (hm : 5 ≤ m) (hr : 1 ≤ r) : 12 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 12) (by decide : 12 ≤ 301) s6AllBatches_sound
    (by decide : coversSBig s6AllBatches 4 12 = true) d hm hr

theorem ulrich_sextic_rank_ge_72_of_dim_ge_13
    {m r : ℕ} (d : IntegralUlrichHypersurfaceChernData m 6 r)
    (hm : 13 ≤ m) (hr : 1 ≤ r) : 72 ≤ r :=
  rank_ge_of_coversSBig (by decide : 1 ≤ 72) (by decide : 72 ≤ 301) s6AllBatches_sound
    (by decide : coversSBig s6AllBatches 12 72 = true) d hm hr

end TruthMines.UlrichBundleRankBounds
