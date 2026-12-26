module

public import TruthMines.Results.UlrichBundleRankBounds.LinearGapAndMidDimBounds
public import TruthMines.Results.UlrichBundleRankBounds.FixedDegreePositiveCharBounds

/-!
# Uniform All-`D ≥ 3` Superlinear Rank Bounds up to `r ≥ 114` for Ulrich Chern Data

Completes the pure-kernel `decide` certification of high-rank certificates `66 ≤ r ≤ 113`
for `D = 3 + t` (`t ≥ 0`), establishing uniform degree-independent rank lower bounds for the
numerical Chern-data axioms `UlrichHypersurfaceChernData m D r` up to `m ≥ 43 ⟹ r ≥ 102` and
`m ≥ 47 ⟹ r ≥ 114`. The geometric passage from an arbitrary Ulrich bundle to
`UlrichHypersurfaceChernData` lies outside the formal proof.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UlrichBundleRankBounds

def p3HiBatch0 : List (ℕ × ℕ × Bool × ℕ) := [
  (66, 34, true, 0x613ba6eab72a678426dd00000000),
  (67, 34, true, 0x3ccd260b33faa42c514d7b19e855540000000000000000),
  (68, 34, true, 0x6bb7a068e2bb282b14e8ef594da8000)
]
theorem p3HiBatch0_ok : checkBatch p3KTable p3ScaleP p3HiBatch0 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch1 : List (ℕ × ℕ × Bool × ℕ) := [
  (69, 34, true, 0x57eb5451cc3ab0bb253a440000000000000000),
  (70, 34, true, 0x9f1acb93c4ecca329770300000000),
  (71, 34, true, 0x3ccd260b33faa42c514d7b19e855540000000000000000)
]
theorem p3HiBatch1_ok : checkBatch p3KTable p3ScaleP p3HiBatch1 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch2 : List (ℕ × ℕ × Bool × ℕ) := [
  (72, 34, true, 0x10a4a58ef525729318f4e80),
  (73, 34, true, 0x3ccd260b33faa42c514d7b19e855540000000000000000),
  (74, 38, true, 0x5134fd31ea416045bf6a389c751838181c800000000)
]
theorem p3HiBatch2_ok : checkBatch p3KTable p3ScaleP p3HiBatch2 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch3 : List (ℕ × ℕ × Bool × ℕ) := [
  (75, 38, true, 0x12a0d22650adb5ab199697e000000000000000000),
  (76, 38, true, 0x10a5746eee11a7f1ee819036c39d6e11b50000),
  (77, 38, true, 0x507aeaa2f9efc4f7c40031ce104be000000000000000000)
]
theorem p3HiBatch3_ok : checkBatch p3KTable p3ScaleP p3HiBatch3 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch4 : List (ℕ × ℕ × Bool × ℕ) := [
  (78, 38, true, 0x50dc82841181f06a011d67ff5800000000),
  (79, 38, true, 0x2ef2a260db6dcba852a968ba73b2006df07a000000000000000000),
  (80, 38, true, 0x64d1d2137eccf5116a38af81d16efc8)
]
theorem p3HiBatch4_ok : checkBatch p3KTable p3ScaleP p3HiBatch4 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch5 : List (ℕ × ℕ × Bool × ℕ) := [
  (81, 38, true, 0x6c4ee2164e276e43c5b78f8ce000000000000000000),
  (82, 38, true, 0xbbca89836db72ea14aa5a2e9cec801b7c1e800000000),
  (83, 38, true, 0x2ef2a260db6dcba852a968ba73b2006df07a000000000000000000)
]
theorem p3HiBatch5_ok : checkBatch p3KTable p3ScaleP p3HiBatch5 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch6 : List (ℕ × ℕ × Bool × ℕ) := [
  (84, 38, true, 0x305216e0313f17de16ac85d70000),
  (85, 38, true, 0x1653ab6bf51ac950ec1e44fbf93b2000000000000000000),
  (86, 38, true, 0xbbca89836db72ea14aa5a2e9cec801b7c1e800000000)
]
theorem p3HiBatch6_ok : checkBatch p3KTable p3ScaleP p3HiBatch6 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch7 : List (ℕ × ℕ × Bool × ℕ) := [
  (87, 38, true, 0x5fb7c849d9b0923d7af9914fc66000000000000000000),
  (88, 42, true, 0xfb1295f580c214d71f498aa148552243affd81700)
]
theorem p3HiBatch7_ok : checkBatch p3KTable p3ScaleP p3HiBatch7 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch8 : List (ℕ × ℕ × Bool × ℕ) := [
  (89, 42, true, 0x702e63e4bb51b793c648b9e2e3f399d9424842af6ce00000000000000000000),
  (90, 42, true, 0x250d28c9d18379f1b4503796c78000000000)
]
theorem p3HiBatch8_ok : checkBatch p3KTable p3ScaleP p3HiBatch8 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch9 : List (ℕ × ℕ × Bool × ℕ) := [
  (91, 42, true, 0x10a4b9ecba1d25e562abd2a97b1266b96f1a00000000000000000000),
  (92, 42, true, 0x9c14056ac1d5de0540652f2569abf7710e4e4684c40000)
]
theorem p3HiBatch9_ok : checkBatch p3KTable p3ScaleP p3HiBatch9 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch10 : List (ℕ × ℕ × Bool × ℕ) := [
  (93, 42, true, 0x17c5ffcd913b8d94b6719e6a3ce5d07bc600000000000000000000),
  (94, 42, true, 0x1c0b98f92ed46de4f1922e78b8fce676509210abdb38000000000)
]
theorem p3HiBatch10_ok : checkBatch p3KTable p3ScaleP p3HiBatch10 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch11 : List (ℕ × ℕ × Bool × ℕ) := [
  (95, 42, true, 0x88ab7bce6c61dc2b8256d0a06695ad6670e00000000000000000000),
  (96, 42, true, 0x2e0f9f9e49636250217c22edd5fd43efcfa)
]
theorem p3HiBatch11_ok : checkBatch p3KTable p3ScaleP p3HiBatch11 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch12 : List (ℕ × ℕ × Bool × ℕ) := [
  (97, 42, true, 0x702e63e4bb51b793c648b9e2e3f399d9424842af6ce00000000000000000000),
  (98, 42, true, 0x519ead7e0e6b838e9fe29f60478bf4555f2138000000000)
]
theorem p3HiBatch12_ok : checkBatch p3KTable p3ScaleP p3HiBatch12 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch13 : List (ℕ × ℕ × Bool × ℕ) := [
  (99, 42, true, 0x18225ef38554a2cb16687653c938e00000000000000000000),
  (100, 42, true, 0xf6b0686e31b5c1e30395055ef69af7b510dc0000)
]
theorem p3HiBatch13_ok : checkBatch p3KTable p3ScaleP p3HiBatch13 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch14 : List (ℕ × ℕ × Bool × ℕ) := [
  (101, 42, true, 0x702e63e4bb51b793c648b9e2e3f399d9424842af6ce00000000000000000000),
  (102, 46, true, 0x6bae7d75eb1fd07758066a045f8f1684ac240000000000)
]
theorem p3HiBatch14_ok : checkBatch p3KTable p3ScaleP p3HiBatch14 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch15 : List (ℕ × ℕ × Bool × ℕ) := [
  (103, 46, true, 0x29a24f85db3f276c21866cb1034e9ff8a037f673c01db030000000000000000000000),
  (104, 46, true, 0x4d9eeee9f14fdf3a9f3770cd1a8e9f9508ae3f88373700)
]
theorem p3HiBatch15_ok : checkBatch p3KTable p3ScaleP p3HiBatch15 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch16 : List (ℕ × ℕ × Bool × ℕ) := [
  (105, 46, true, 0xd4ba2472c08bd76322b77616eb0000000000000000000000),
  (106, 43, true, 0x1c0b98f92ed46de4f1922e78b8fce676509210abdb38000000000)
]
theorem p3HiBatch16_ok : checkBatch p3KTable p3ScaleP p3HiBatch16 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch17 : List (ℕ × ℕ × Bool × ℕ) := [
  (107, 43, true, 0xe05cc7c976a36f278c9173c5c7e733b28490855ed9c00000000000000000000),
  (108, 43, true, 0x132ba28fa10f8524e69e64c4a2fd147c0000)
]
theorem p3HiBatch17_ok : checkBatch p3KTable p3ScaleP p3HiBatch17 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch18 : List (ℕ × ℕ × Bool × ℕ) := [
  (109, 43, true, 0xe05cc7c976a36f278c9173c5c7e733b28490855ed9c00000000000000000000),
  (110, 46, true, 0x1002255c91886cd4f9bb1d622d856122e2863c0000000000)
]
theorem p3HiBatch18_ok : checkBatch p3KTable p3ScaleP p3HiBatch18 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch19 : List (ℕ × ℕ × Bool × ℕ) := [
  (111, 46, true, 0xd24528e1120bf63526b29435833f31291fb50000000000000000000000),
  (112, 46, true, 0x1a8158a0a9f268a2df7273bfdfddee385efe6967aa8)
]
theorem p3HiBatch19_ok : checkBatch p3KTable p3ScaleP p3HiBatch19 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatch20 : List (ℕ × ℕ × Bool × ℕ) := [
  (113, 46, true, 0x29a24f85db3f276c21866cb1034e9ff8a037f673c01db030000000000000000000000)
]
theorem p3HiBatch20_ok : checkBatch p3KTable p3ScaleP p3HiBatch20 = true := by
  rw [← checkBatchStrict_eq]
  decide
def p3HiBatches : List (List (ℕ × ℕ × Bool × ℕ)) := [p3HiBatch0, p3HiBatch1, p3HiBatch2, p3HiBatch3, p3HiBatch4, p3HiBatch5, p3HiBatch6, p3HiBatch7, p3HiBatch8, p3HiBatch9, p3HiBatch10, p3HiBatch11, p3HiBatch12, p3HiBatch13, p3HiBatch14, p3HiBatch15, p3HiBatch16, p3HiBatch17, p3HiBatch18, p3HiBatch19, p3HiBatch20]
theorem p3HiBatches_sound :
    ∀ b ∈ p3HiBatches, ∀ x ∈ b, ∀ {m D : ℕ}, x.2.1 < m → 3 ≤ D →
      IsEmpty (UlrichHypersurfaceChernData m D x.1) := by
  intro b hb
  simp only [p3HiBatches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch0_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch1_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch2_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch3_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch4_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch5_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch6_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch7_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch8_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch9_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch10_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch11_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch12_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch13_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch14_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch15_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch16_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch17_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch18_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch19_ok
  · exact checkBatch_sound (by decide : 1 ≤ 3) p3KTable_ok p3HiBatch20_ok

def p3AllBatches : List (List (ℕ × ℕ × Bool × ℕ)) := p3LowBatches ++ p3HiBatches

theorem p3AllBatches_sound :
    ∀ b ∈ p3AllBatches, ∀ x ∈ b, ∀ {m D : ℕ}, x.2.1 < m → 3 ≤ D →
      IsEmpty (UlrichHypersurfaceChernData m D x.1) := by
  intro b hb
  rcases List.mem_append.1 hb with hlow | hhi
  · exact p3LowBatches_sound b hlow
  · exact p3HiBatches_sound b hhi

theorem ulrich_rank_ge_2_of_dim_ge_3
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 3 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 2 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 2) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 2 1 1 = true) d hm hD hr

theorem ulrich_rank_ge_4_of_dim_ge_5
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 5 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 4 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 4) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 4 1 3 = true) d hm hD hr

theorem ulrich_rank_ge_6_of_dim_ge_7
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 7 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 6 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 6) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 6 1 5 = true) d hm hD hr

theorem ulrich_rank_ge_9_of_dim_ge_9
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 9 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 9 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 9) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 8 1 8 = true) d hm hD hr

theorem ulrich_rank_ge_10_of_dim_ge_10
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 10 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 10 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 10) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 9 1 9 = true) d hm hD hr

theorem ulrich_rank_ge_15_of_dim_ge_13
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 13 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 15 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 15) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 12 1 14 = true) d hm hD hr

theorem ulrich_rank_ge_17_of_dim_ge_14
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 14 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 17 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 17) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 13 1 16 = true) d hm hD hr

theorem ulrich_rank_ge_25_of_dim_ge_18
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 18 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 25 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 25) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 17 1 24 = true) d hm hD hr

theorem ulrich_rank_ge_34_of_dim_ge_22
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 22 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 34 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 34) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 21 1 33 = true) d hm hD hr

theorem ulrich_rank_ge_44_of_dim_ge_26
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 26 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 44 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 44) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 25 1 43 = true) d hm hD hr

theorem ulrich_rank_ge_60_of_dim_ge_31
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 31 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 60 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 60) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 30 1 59 = true) d hm hD hr

theorem ulrich_rank_ge_74_of_dim_ge_35
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 35 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 74 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 74) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 34 1 73 = true) d hm hD hr

theorem ulrich_rank_ge_88_of_dim_ge_39
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 39 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 88 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 88) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 38 1 87 = true) d hm hD hr

theorem ulrich_rank_ge_102_of_dim_ge_43
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 43 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 102 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 102) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 42 1 101 = true) d hm hD hr

theorem ulrich_rank_ge_114_of_dim_ge_47
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r)
    (hm : 47 ≤ m) (hD : 3 ≤ D) (hr : 1 ≤ r) : 114 ≤ r :=
  rank_ge_of_coversKRange (by decide : 1 ≤ 114) p3AllBatches_sound
    (by decide : coversKRange p3AllBatches 46 1 113 = true) d hm hD hr

/-! ## Explicit Quintic Ninefold (`m = 9, D = 5, r = 15 < 16`) Method-Obstruction Witness -/

/-- Explicit ambient-integer Chern numbers `γ_j = C_j(15, 5)` (`0 ≤ j ≤ 9`) on a quintic ninefold. -/
def quinticNinefoldRank15Gamma : ℕ → ℤ
  | 0 => 1
  | 1 => 30
  | 2 => 435
  | 3 => 4030
  | 4 => 26568
  | 5 => 131472
  | 6 => 502920
  | 7 => 1512720
  | 8 => 3598452
  | 9 => 6679640
  | _ => 0

private def quinticNinefoldWhitneySumZ (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose (15 * 5) (k - j) : ℤ) -
      (Nat.choose (15 - j) (k - j) : ℤ) * (5 : ℤ) ^ (k - j)) *
      (-1 : ℤ) ^ (k - j) * quinticNinefoldRank15Gamma j

private theorem quinticNinefoldWhitneySumZ_eq_zero (k : ℕ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    quinticNinefoldWhitneySumZ k = 0 := by
  have hk_cases :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit `IntegralUlrichHypersurfaceChernData 9 5 15` model demonstrating that the four-term
Whitney resolution identity, Fulton–Lazarsfeld Chern positivity, ambient/integral Chow integrality,
and `KU^0` divisibility (`5 ∣ 15`) are jointly satisfied at sub-BGS rank `15 < 16 = 2^4`. -/
def quinticNinefoldRank15Model : IntegralUlrichHypersurfaceChernData 9 5 15 where
  gamma := fun j => (quinticNinefoldRank15Gamma j : ℚ)
  gamma_zero := rfl
  gamma_nonneg := fun j hj => by
    have hz : (0 : ℤ) ≤ quinticNinefoldRank15Gamma j := by
      have hj_cases :
          j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
          j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
        omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact_mod_cast hz
  gamma_eq_zero_of_gt_rank := fun j hrj hjm => by omega
  whitney_four_term := fun k hk1 hk9 => by
    have hz := quinticNinefoldWhitneySumZ_eq_zero k hk1 hk9
    have hq : ((quinticNinefoldWhitneySumZ k : ℤ) : ℚ) = 0 := by exact_mod_cast hz
    unfold quinticNinefoldWhitneySumZ at hq
    push_cast at hq
    exact hq
  deg_mul_gamma_int := fun j _ =>
    ⟨5 * quinticNinefoldRank15Gamma j, by push_cast; rfl⟩


end TruthMines.Results.UlrichBundleRankBounds
