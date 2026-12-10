import TruthMines.MulticolorRamsey.SubBoundReductions

/-!
# Frontier-input Three-Color Bounds

The certificate and recurrence theorems state their numerical inputs in `FrontierRamseyHypotheses`.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

private def frontFourFiveFiveTarget : Fin 3 → ℕ := ![4, 5, 5]

private def frontFourFiveFiveDegCap : Fin 3 → ℕ := ![315, 470, 470]

private def frontFourFiveFiveSubBounds : Fin 9 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 5, 5], 46)
  | ⟨1, _⟩ => (![3, 4, 5], 137)
  | ⟨2, _⟩ => (![4, 3, 5], 137)
  | ⟨3, _⟩ => (![3, 5, 4], 137)
  | ⟨4, _⟩ => (![2, 4, 5], 25)
  | ⟨5, _⟩ => (![4, 4, 4], 198)
  | ⟨6, _⟩ => (![3, 4, 4], 73)
  | ⟨7, _⟩ => (![3, 3, 5], 57)
  | ⟨8, _⟩ => (![4, 5, 3], 137)

private def frontFourFiveFiveSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨8375100298, 0, 0, 0⟩, ⟨0, 0, 3924129753, 0⟩, ⟨0, 3924129753, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 3924129753, 0⟩, ⟨0, 4548802169, 0, 0⟩, ⟨3924129753, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 3924129753, 0, 0⟩, ⟨3924129753, 0, 0, 0⟩, ⟨0, 0, 4548802169, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def frontFourFiveFiveSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 1107217346, 1107217346, 0⟩, ⟨1107217346, 4210765617, 0, 0⟩, ⟨1107217346, 0, 4210765617, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨1107217346, 4210765617, 0, 0⟩, ⟨4210765617, 0, 1255256815, 0⟩, ⟨0, 1255256815, 1255256815, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨1107217346, 0, 4210765617, 0⟩, ⟨0, 1255256815, 1255256815, 0⟩, ⟨4210765617, 1255256815, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def frontFourFiveFiveCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[⟨26726262, none, (some 0), (some 0), 44, 0, ⟨6, 0, 0, 0⟩⟩], [⟨2937969, none, (some 0), (some 1), 136, 1, ⟨2, 4, 0, 0⟩⟩, ⟨131615789, none, (some 1), (some 1), 136, 2, ⟨0, 6, 0, 0⟩⟩, ⟨24392560, (some 0), none, (some 2), 136, 3, ⟨1, 0, 4, 0⟩⟩, ⟨15576276, (some 0), (some 0), (some 1), 24, 4, ⟨3, 4, 0, 0⟩⟩], [], []⟩, ⟨[], [⟨71809009, (some 0), (some 0), none, 45, 0, ⟨3, 0, 0, 0⟩⟩], [⟨25036855, none, (some 0), (some 2), 136, 3, ⟨2, 0, 4, 0⟩⟩, ⟨89303350, none, (some 2), (some 0), 136, 3, ⟨4, 0, 2, 0⟩⟩, ⟨37094716, none, (some 2), (some 1), 197, 5, ⟨0, 4, 2, 0⟩⟩, ⟨40221507, (some 0), (some 1), none, 136, 1, ⟨1, 2, 0, 0⟩⟩, ⟨6230510, (some 0), (some 1), (some 2), 72, 6, ⟨1, 2, 4, 0⟩⟩, ⟨52811236, (some 0), (some 2), none, 136, 3, ⟨1, 0, 2, 0⟩⟩, ⟨6230510, (some 0), (some 2), (some 1), 72, 6, ⟨1, 4, 2, 0⟩⟩, ⟨3115255, (some 2), (some 1), (some 0), 72, 6, ⟨4, 2, 1, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [⟨6230510, (some 0), (some 1), (some 1), 56, 7, ⟨1, 6, 0, 0⟩⟩], [⟨63533948, none, (some 2), (some 2), 136, 8, ⟨0, 0, 6, 0⟩⟩, ⟨433335, (some 0), none, (some 1), 136, 1, ⟨1, 4, 0, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def frontFourFiveFiveSqs : Quad (List SqNat) := ⟨[⟨234, ⟨⟨⟨false, 0⟩, ⟨false, 96⟩, ⟨true, 96⟩, ⟨false, 0⟩⟩, ⟨⟨false, 96⟩, ⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 96⟩, ⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨968, ⟨⟨⟨false, 0⟩, ⟨false, 48⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 35⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 0⟩, ⟨true, 35⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨9500748, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨160620, ⟨⟨⟨false, 0⟩, ⟨false, 4⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨true, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 4⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨12169, ⟨⟨⟨false, 48⟩, ⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨true, 5⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 3⟩, ⟨true, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨6957964, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨1028, ⟨⟨⟨false, 0⟩, ⟨false, 96⟩, ⟨true, 79⟩, ⟨false, 0⟩⟩, ⟨⟨true, 96⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 79⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨148724, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨64597, ⟨⟨⟨false, 3⟩, ⟨false, 10⟩, ⟨false, 8⟩, ⟨false, 0⟩⟩, ⟨⟨false, 10⟩, ⟨false, 2⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨false, 8⟩, ⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨25692, ⟨⟨⟨false, 0⟩, ⟨false, 24⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 24⟩, ⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3128, ⟨⟨⟨false, 0⟩, ⟨false, 32⟩, ⟨true, 28⟩, ⟨false, 0⟩⟩, ⟨⟨true, 32⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 28⟩, ⟨true, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨200, ⟨⟨⟨false, 89⟩, ⟨true, 76⟩, ⟨true, 7⟩, ⟨false, 0⟩⟩, ⟨⟨true, 76⟩, ⟨true, 96⟩, ⟨false, 83⟩, ⟨false, 0⟩⟩, ⟨⟨true, 7⟩, ⟨false, 83⟩, ⟨true, 25⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1313, ⟨⟨⟨false, 24⟩, ⟨true, 48⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 36⟩, ⟨false, 28⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 28⟩, ⟨true, 22⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4787, ⟨⟨⟨false, 48⟩, ⟨true, 21⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 21⟩, ⟨false, 27⟩, ⟨false, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 12⟩, ⟨false, 5⟩, ⟨true, 32⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [], []⟩

private def frontFourFiveFiveCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def frontFourFiveFiveReps : List RawPat := [⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

private def frontFourFiveFiveRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 0, 1⟩) (.leaf ⟨1, 1, 1, 2, 2, 2⟩)) (.leaf ⟨0, 0, 1, 2, 1, 2⟩)) (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 1, 2, 2, 0⟩))) (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 1, 1, 1, 1, 2⟩)) (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 1, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 2⟩)) (.leaf ⟨0, 1, 1, 1, 1, 0⟩)) (.node (.leaf ⟨0, 0, 1, 1, 1, 1⟩) (.leaf ⟨0, 1, 2, 1, 2, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 0, 1, 2⟩) (.leaf ⟨0, 1, 1, 1, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 1⟩) (.leaf ⟨1, 1, 1, 1, 1, 2⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 1, 1⟩) (.leaf ⟨1, 1, 2, 2, 1, 1⟩)) (.leaf ⟨0, 0, 1, 2, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 1, 2, 2, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 0, 1, 1⟩) (.leaf ⟨0, 1, 1, 1, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨1, 1, 1, 1, 1, 1⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 1, 1, 1, 1, 1⟩)) (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 1, 1, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 1⟩) (.leaf ⟨1, 1, 1, 1, 2, 2⟩))))))

private def frontFourFiveFiveColsTree : BinLookup (Quad ℕ) := (.node (.leaf ⟨0, 1, 2, 3⟩) (.leaf ⟨0, 2, 1, 3⟩))

private def frontFourFiveFiveWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0x120020200220000020001000002000000200000ffff, 0x4230402020400000400030001040000020101010003, 0x3200420012400000422040302050000012102030023, 0⟩, ⟨0x62c060202080000060005000108000002060106000c, 0xc000b02090200000b000a0008020000090008000700, 0x110010020e2a000010000f000e0200000e270e000d00, 0⟩, ⟨0x5200620012800000622060c020e00000126020c002c, 0xf2010200e220000102211200e0a00000e200e070d07, 0xa200b20082200000b220c2009220000082009200720, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xe260e010d010000090108010701000002070107000d, 0x10010f010e0300000b010a0108030000060105010109, 0x110110030e2b00000c010b0309030000062d06030209, 0⟩, ⟨0x102c11260e1400000b060a06080c0000040603060112, 0x170016001500000014001300120000000b070a07080d, 0x19261900180000001701160115010000102d11270e15, 0⟩, ⟨0xf2610260e2c00000c060b0c090c0000042d040c0212, 0x1a211a0018100000170616061506000010070f070e0d, 0x16271727152700001c211c001b0000000b2d0c27092d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x8210921072100000e210e060d0600000127020d002d, 0xb230c2109230000102311210e0b00000623060d020f, 0xa210b21082300000f2110210e230000052106210129, 0⟩, ⟨0xb2c0c26092c000010060f060e0c0000042c040d0213, 0x1c201c011b01000017071607150700000c070b0d090d, 0x16261726152600001a201a01181100000f2710270e2d, 0⟩, ⟨0xa260b26082c00001106100c0e340000032604260132, 0x162117211521000019201906180600001107100d0e35, 0x132014201220000016201720152000000a270b27082d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0xe280904020a00000e040804010a00000d0407040010, 0x10040b04060400000f040a04050400000e050805010b, 0x11040c040630000010050b05060500000e290905020b, 0⟩, ⟨0x102e0b080408000011280a08030800000e12080e0114, 0x170214020b0a0000160213020a0a0000150212020810, 0x192817041030000019021604112a0000180215040e17, 0⟩, ⟨0xf280c080430000010280b0e040e00000e2e090e0214, 0x1a241708100a00001a0216080f0a0000180d15080e10, 0x162a1c240b300000172a1c020c2a0000152a1b020930, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x180315050e16000015031203081100000e13080f0115, 0x19031605112b0000160313030a0b000011290a090309, 0x1929170510310000170314030b0b0000102f0b090409, 0⟩, ⟨0x1a0c160e0f140000160c130c0a1400000f120a120512, 0x1f001e02161000001e001d0013100000160d130d0a15, 0x20001f041a1000001f011e03161100001a0d160f0f15, 0⟩, ⟨0x1a32170e10140000170c140c0b14000010120b120612, 0x20291f08191000001f061e0c16160000190d16131135, 0x1f35220217370000220021001c10000017351c0d0c35, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x152b1b0309310000180c15090e1100000e2f090f0215, 0x172b1c030c2b00001a0316090f0b000010290b0f040f, 0x162b1c250b3100001a251709100b00000f290c090431, 0⟩, ⟨0x17341c0c0c340000190c16121134000010130b130613, 0x220121011c1100001f071e0d16170000170d140d0b15, 0x1f3422031736000020281f09191100001a33170f1015, 0⟩, ⟨0x16341c2e0b360000192e17121036000011120c120636, 0x1f2b220c1731000020061f121a160000192f17131037, 0x1e302124143000001f2a220d1730000016351c2f0b37, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x8240e24012a000009240e080210000007240d080030, 0xb251025062500000c2411240610000009250e090211, 0xa240f24052400000b2410240624000008250e25012b, 0⟩, ⟨0xb2e1008042e00000c280f0804100000092e0e0e0216, 0x1c22170a0c0a00001c04160a0b1000001b04150a0910, 0x16281a220f2a000017281a04102a00001528180f0e30, 0⟩, ⟨0xa281108032800000b28100e04280000082e0e320134, 0x16241922110a00001724190810100000152418080e37, 0x132216220a2a0000142217220b2a0000122215220830, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1529180e0e3100001b05150b09110000092f0e0f0217, 0x17291a05102b00001c05160b0b1100000c290f090411, 0x16291a230f2b00001c23170b0c0b00000b2f1009042f, 0⟩, ⟨0x1732190e101600001c0e16140b1600000c3211320616, 0x22041f0a1710000021041e10141000001c0f16150b17, 0x1f3220261a36000022051f0b171100001733190f1017, 0⟩, ⟨0x1632192c111400001c2c17140c1400000b3310330633, 0x1f29200819310000220e1f1417160000172f1a131035, 0x1e2d1f2716370000212122101c310000142d172d0b35, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1223152308310000152518090e360000082f0e330135, 0x142317230b2b000017251909101100000b29100f0429, 0x132316230a2b000016251923110b00000a2911090329, 0⟩, ⟨0x142c172c0b340000172e1a12103400000b3210320632, 0x212022111c300000220f1f15171700001c2d17150c15, 0x1e2c1f26163600001f282009193000001633192d1115, 0⟩, ⟨0x132c162c0a340000162e1a2c0f3400000a320f320532, 0x1e231f21163100001f2420201a300000162f1a2d0f35, 0x1d201e20133000001e221f2016300000132d162d0a35, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def frontFourFiveFiveCert : FourVertexCertData :=
  { sPos := frontFourFiveFiveSPos
    sNeg := frontFourFiveFiveSNeg
    caps := frontFourFiveFiveCaps
    sqs := frontFourFiveFiveSqs
    cols := frontFourFiveFiveCols
    reps := frontFourFiveFiveReps
    repsTree := frontFourFiveFiveRepsTree
    colsTree := frontFourFiveFiveColsTree
    witGrid := frontFourFiveFiveWitGrid }

private theorem frontFourFiveFiveMetaOk :
    checkCertMeta 1201 frontFourFiveFiveTarget frontFourFiveFiveDegCap frontFourFiveFiveSubBounds frontFourFiveFiveCert = true := by
  decide

private theorem frontFourFiveFiveProfilesOk :
    checkProfilesQuad frontFourFiveFiveCert.sPos frontFourFiveFiveCert.sNeg 315 470 470 0
      (315 + 470 + 470 + 0 - (1201 - 1)) = true := by
  change checkProfilesQuad frontFourFiveFiveSPos frontFourFiveFiveSNeg 315 470 470 0
    (315 + 470 + 470 + 0 - (1201 - 1)) = true
  decide

private def frontFourFiveFiveRepsPartA : List RawPat := [⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩]

private def frontFourFiveFiveRepsPartB : List RawPat := [⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩]

private def frontFourFiveFiveRepsPartC : List RawPat := [⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

set_option maxHeartbeats 400000 in
private theorem frontFourFiveFiveOrbitsPartAOk :
    checkOrbitsFast (1201 - 3) frontFourFiveFiveSPos frontFourFiveFiveSNeg frontFourFiveFiveCaps frontFourFiveFiveSqs
      frontFourFiveFiveCols allRawVps frontFourFiveFiveRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem frontFourFiveFiveOrbitsPartBOk :
    checkOrbitsFast (1201 - 3) frontFourFiveFiveSPos frontFourFiveFiveSNeg frontFourFiveFiveCaps frontFourFiveFiveSqs
      frontFourFiveFiveCols allRawVps frontFourFiveFiveRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem frontFourFiveFiveOrbitsPartCOk :
    checkOrbitsFast (1201 - 3) frontFourFiveFiveSPos frontFourFiveFiveSNeg frontFourFiveFiveCaps frontFourFiveFiveSqs
      frontFourFiveFiveCols allRawVps frontFourFiveFiveRepsPartC = true := by
  decide

private theorem frontFourFiveFiveOrbitsOk :
    checkOrbitsFast (1201 - 3) frontFourFiveFiveCert.sPos frontFourFiveFiveCert.sNeg frontFourFiveFiveCert.caps frontFourFiveFiveCert.sqs
      frontFourFiveFiveCert.cols allRawVps frontFourFiveFiveCert.reps = true := by
  change checkOrbitsFast (1201 - 3) frontFourFiveFiveSPos frontFourFiveFiveSNeg frontFourFiveFiveCaps frontFourFiveFiveSqs
    frontFourFiveFiveCols allRawVps frontFourFiveFiveReps = true
  have hSplit : frontFourFiveFiveReps = ((frontFourFiveFiveRepsPartA ++ frontFourFiveFiveRepsPartB) ++ frontFourFiveFiveRepsPartC) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append frontFourFiveFiveOrbitsPartAOk frontFourFiveFiveOrbitsPartBOk) frontFourFiveFiveOrbitsPartCOk)

set_option maxHeartbeats 400000 in
private theorem frontFourFiveFiveWitnessOk :
    checkAllPatsQuad frontFourFiveFiveTarget frontFourFiveFiveCert.reps.length frontFourFiveFiveCert.cols.length
      frontFourFiveFiveCert.repsTree frontFourFiveFiveCert.colsTree allRawVpsTree frontFourFiveFiveCert.witGrid = true := by
  have hlenR : frontFourFiveFiveCert.reps.length = 35 := rfl
  have hlenC : frontFourFiveFiveCert.cols.length = 2 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad frontFourFiveFiveTarget 35 2
    frontFourFiveFiveRepsTree frontFourFiveFiveColsTree allRawVpsTree frontFourFiveFiveWitGrid = true
  decide

/-- `R(4, 5, 5) ≤ 1201` under the frontier hypotheses. -/
theorem ramsey_four_clique_two_five_cliques_frontier (hFront : FrontierRamseyHypotheses) :
    RamseyUpperBound ![4, 5, 5] 1201 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 1201)
    (t := frontFourFiveFiveTarget) (degCap := frontFourFiveFiveDegCap) ?_
    (subBounds := frontFourFiveFiveSubBounds) ?_ frontFourFiveFiveCert
    315 470 470 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    frontFourFiveFiveMetaOk frontFourFiveFiveProfilesOk frontFourFiveFiveOrbitsOk frontFourFiveFiveWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorThreeFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorFourFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hFront.threeColorFourFourFive
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hFront.twoColorFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 1), (some 0), (some 2)] (by decide) hFront.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hFront.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hFront.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorFourFourFour
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorThreeFourFour
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorThreeThreeFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 1), (some 2), (some 0)] (by decide) hFront.threeColorThreeFourFive

private def frontThreeSixSixTarget : Fin 3 → ℕ := ![3, 6, 6]

private def frontThreeSixSixDegCap : Fin 3 → ℕ := ![159, 618, 618]

private def frontThreeSixSixSubBounds : Fin 5 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![3, 4, 6], 245)
  | ⟨1, _⟩ => (![2, 4, 6], 40)
  | ⟨2, _⟩ => (![2, 6, 6], 160)
  | ⟨3, _⟩ => (![2, 5, 5], 46)
  | ⟨4, _⟩ => (![3, 6, 4], 245)

private def frontThreeSixSixSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨30090207658, 0, 0, 0⟩, ⟨0, 1954562079, 0, 0⟩, ⟨0, 0, 1954562079, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 1954562079, 0, 0⟩, ⟨1954562079, 0, 94941405, 0⟩, ⟨0, 94941405, 94941405, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 1954562079, 0⟩, ⟨0, 94941405, 94941405, 0⟩, ⟨1954562079, 94941405, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def frontThreeSixSixSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 2268560498, 2268560498, 0⟩, ⟨2268560498, 0, 1694258109, 0⟩, ⟨2268560498, 1694258109, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨2268560498, 0, 1694258109, 0⟩, ⟨0, 305884660, 0, 0⟩, ⟨1694258109, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨2268560498, 1694258109, 0, 0⟩, ⟨1694258109, 0, 0, 0⟩, ⟨0, 0, 305884660, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def frontThreeSixSixCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[], [⟨195913801, none, (some 1), (some 1), 244, 0, ⟨0, 6, 0, 0⟩⟩, ⟨203657633, (some 0), (some 1), (some 1), 39, 1, ⟨1, 6, 0, 0⟩⟩], [], []⟩, ⟨[], [], [⟨603603, none, none, (some 0), 159, 2, ⟨4, 0, 0, 0⟩⟩, ⟨13110205, none, (some 0), none, 158, 2, ⟨2, 0, 0, 0⟩⟩, ⟨1411200, (some 0), (some 2), (some 1), 45, 3, ⟨1, 4, 2, 0⟩⟩, ⟨352800, (some 1), (some 2), (some 0), 45, 3, ⟨4, 1, 2, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [⟨1913417, none, (some 1), (some 1), 243, 0, ⟨0, 6, 0, 0⟩⟩, ⟨705600, (some 0), (some 1), (some 1), 39, 1, ⟨1, 6, 0, 0⟩⟩], [⟨4390405, none, (some 2), (some 2), 244, 4, ⟨0, 0, 6, 0⟩⟩, ⟨1683910, (some 0), none, none, 159, 2, ⟨1, 0, 0, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def frontThreeSixSixSqs : Quad (List SqNat) := ⟨[⟨25660713, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨405977, ⟨⟨⟨false, 0⟩, ⟨false, 4⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 4⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨709, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨true, 41⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨false, 41⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨488236, ⟨⟨⟨false, 0⟩, ⟨false, 8⟩, ⟨true, 8⟩, ⟨false, 0⟩⟩, ⟨⟨false, 8⟩, ⟨false, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 8⟩, ⟨false, 0⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3870921, ⟨⟨⟨false, 0⟩, ⟨false, 3⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨true, 3⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨200, ⟨⟨⟨false, 0⟩, ⟨false, 24⟩, ⟨false, 24⟩, ⟨false, 0⟩⟩, ⟨⟨false, 24⟩, ⟨false, 1⟩, ⟨true, 20⟩, ⟨false, 0⟩⟩, ⟨⟨false, 24⟩, ⟨true, 20⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨63122, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 11⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨680, ⟨⟨⟨false, 0⟩, ⟨false, 3⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 3⟩, ⟨false, 0⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 2⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4509, ⟨⟨⟨false, 0⟩, ⟨false, 6⟩, ⟨false, 11⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 0⟩, ⟨true, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 11⟩, ⟨false, 12⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3847, ⟨⟨⟨false, 48⟩, ⟨true, 33⟩, ⟨false, 14⟩, ⟨false, 0⟩⟩, ⟨⟨true, 33⟩, ⟨true, 3⟩, ⟨false, 10⟩, ⟨false, 0⟩⟩, ⟨⟨false, 14⟩, ⟨false, 10⟩, ⟨true, 7⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨331, ⟨⟨⟨false, 11⟩, ⟨false, 36⟩, ⟨false, 11⟩, ⟨false, 0⟩⟩, ⟨⟨false, 36⟩, ⟨false, 48⟩, ⟨true, 25⟩, ⟨false, 0⟩⟩, ⟨⟨false, 11⟩, ⟨true, 25⟩, ⟨true, 21⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨994, ⟨⟨⟨false, 64⟩, ⟨true, 26⟩, ⟨false, 34⟩, ⟨false, 0⟩⟩, ⟨⟨true, 26⟩, ⟨false, 5⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 34⟩, ⟨true, 3⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨15880, ⟨⟨⟨false, 48⟩, ⟨true, 20⟩, ⟨false, 26⟩, ⟨false, 0⟩⟩, ⟨⟨true, 20⟩, ⟨false, 4⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 26⟩, ⟨true, 2⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨19399, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 11⟩, ⟨true, 5⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [], []⟩

private def frontThreeSixSixCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def frontThreeSixSixReps : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

private def frontThreeSixSixRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 1, 1, 1, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨1, 1, 1, 1, 1, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 1, 2, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 2, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 1⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 1, 1, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 1⟩) (.leaf ⟨1, 1, 1, 1, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)) (.leaf ⟨0, 1, 1, 1, 1, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 1, 1, 1, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 1⟩) (.leaf ⟨1, 1, 1, 1, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 1⟩) (.leaf ⟨0, 1, 2, 1, 2, 1⟩)) (.node (.leaf ⟨0, 1, 1, 1, 1, 0⟩) (.leaf ⟨1, 1, 2, 2, 1, 2⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 1, 2, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨1, 1, 1, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 1⟩)) (.leaf ⟨0, 1, 1, 1, 1, 2⟩)))))

private def frontThreeSixSixColsTree : BinLookup (Quad ℕ) := (.node (.leaf ⟨0, 1, 2, 3⟩) (.leaf ⟨0, 2, 1, 3⟩))

private def frontThreeSixSixWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x1230102ffff000001000000ffff0000ffffffffffff, 0x200120ffff000001220103ffff0000ffffffffffff, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x7000602040200000600050003020000040003000200, 0xc000b02092a00000b000a0009020000092709000800, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0xa200b20092200000b220c20090a0000092009070807, 0x5200620032200000622072004220000032004200220, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x9260901080100000401030102010000ffffffffffff, 0xb010a01090300000601050103030000ffffffffffff, 0xc010b03092b00000701060304030000ffffffffffff, 0⟩, ⟨0xb2c0c260914000006060506030c000001060006ffff, 0x12001100100000000f000e000d00000006070507030d, 0x142614001300000012011101100100000b2d0c270915, 0⟩, ⟨0xa260b26092c00000706060c040c0000012d010cffff, 0x152115001310000012061106100600000b070a07090d, 0x11271227102700001721170016000000062d0727042d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x3210421022100000921090608060000ffffffffffff, 0x6230721042300000b230c21090b0000ffffffffffff, 0x5210621032300000a210b2109230000ffffffffffff, 0⟩, ⟨0x62c0726042c00000b060a06090c0000012c010dffff, 0x172017011601000012071107100700000707060d040d, 0x112612261026000015201501131100000a270b27092d, 0⟩, ⟨0x5260626032c00000c060b0c0934000000260126ffff, 0x112112211021000014201406130600000c070b0d0935, 0xe200f200d200000112012201020000005270627032d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x9280404ffff000009040304ffff000008040204ffff, 0xb040604ffff00000a040504ffff000009050305ffff, 0xc040704ffff00000b050605ffff000009290405ffff, 0⟩, ⟨0xb2e0608010800000c280508000800000912030effff, 0x12020f02060a000011020e02050a000010020d020310, 0x142812040b300000140211040c2a0000130210040917, 0⟩, ⟨0xa280708013000000b28060e010e0000092e040effff, 0x152412080b0a0000150211080a0a0000130d10080910, 0x112a172406300000122a1702072a0000102a16020430, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x130310050916000010030d03031100000913030fffff, 0x140311050c2b000011030e03050b00000c2905090009, 0x142912050b31000012030f03060b00000b2f06090109, 0⟩, ⟨0x150c110e0a140000110c0e0c051400000a120512ffff, 0x1a00190211100000190018000e100000110d0e0d0515, 0x1b001a04151000001a01190311110000150d110f0a15, 0⟩, ⟨0x1532120e0b140000120c0f0c061400000b120612ffff, 0x1b291a08141000001a06190c11160000140d11130c35, 0x1a351d02123700001d001c00171000001235170d0735, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x102b160304310000130c100909110000092f040fffff, 0x122b1703072b0000150311090a0b00000b29060f010f, 0x112b172506310000152512090b0b00000a2907090131, 0⟩, ⟨0x1234170c07340000140c11120c3400000b130613ffff, 0x1d011c01171100001a07190d11170000120d0f0d0615, 0x1a341d03123600001b281a09141100001533120f0b15, 0⟩, ⟨0x1134172e06360000142e12120b3600000c120712ffff, 0x1a2b1d0c123100001b061a1215160000142f12130b37, 0x19301c240f3000001a2a1d0d123000001135172f0637, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x3240924ffff000004240908ffff000002240808ffff, 0x6250b25ffff000007240c24ffff000004250909ffff, 0x5240a24ffff000006240b24ffff000003250925ffff, 0⟩, ⟨0x62e0b08012e000007280a0801100000042e090effff, 0x1722120a070a00001704110a061000001604100a0410, 0x112815220a2a0000122815040b2a00001028130f0930, 0⟩, ⟨0x5280c080028000006280b0e01280000032e0932ffff, 0x112414220c0a0000122414080b100000102413080937, 0xe221122052a00000f221222062a00000d2210220330, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1029130e093100001605100b04110000042f090fffff, 0x122915050b2b00001705110b0611000007290a090111, 0x112915230a2b00001723120b070b0000062f0b09012f, 0⟩, ⟨0x1232140e0b160000170e11140616000007320c32ffff, 0x1d041a0a121000001c0419100f100000170f11150617, 0x1a321b26153600001d051a0b121100001233140f0b17, 0⟩, ⟨0x1132142c0c140000172c12140714000006330b33ffff, 0x1a291b08143100001d0e1a1412160000122f15130b35, 0x192d1a27113700001c211d10173100000f2d122d0635, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xd231023033100001025130909360000032f0933ffff, 0xf231223062b0000122514090b11000006290b0f0129, 0xe231123052b0000112514230c0b000005290c090029, 0⟩, ⟨0xf2c122c06340000122e15120b34000006320b32ffff, 0x1c201d11173000001d0f1a1512170000172d12150715, 0x192c1a26113600001a281b09143000001133142d0c15, 0⟩, ⟨0xe2c112c05340000112e152c0a34000005320a32ffff, 0x19231a21113100001a241b2015300000112f152d0a35, 0x182019200e30000019221a20113000000e2d112d0535, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def frontThreeSixSixCert : FourVertexCertData :=
  { sPos := frontThreeSixSixSPos
    sNeg := frontThreeSixSixSNeg
    caps := frontThreeSixSixCaps
    sqs := frontThreeSixSixSqs
    cols := frontThreeSixSixCols
    reps := frontThreeSixSixReps
    repsTree := frontThreeSixSixRepsTree
    colsTree := frontThreeSixSixColsTree
    witGrid := frontThreeSixSixWitGrid }

private theorem frontThreeSixSixMetaOk :
    checkCertMeta 1330 frontThreeSixSixTarget frontThreeSixSixDegCap frontThreeSixSixSubBounds frontThreeSixSixCert = true := by
  decide

private theorem frontThreeSixSixProfilesOk :
    checkProfilesQuad frontThreeSixSixCert.sPos frontThreeSixSixCert.sNeg 159 618 618 0
      (159 + 618 + 618 + 0 - (1330 - 1)) = true := by
  change checkProfilesQuad frontThreeSixSixSPos frontThreeSixSixSNeg 159 618 618 0
    (159 + 618 + 618 + 0 - (1330 - 1)) = true
  decide

private def frontThreeSixSixRepsPartA : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩]

private def frontThreeSixSixRepsPartB : List RawPat := [⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩]

private def frontThreeSixSixRepsPartC : List RawPat := [⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

set_option maxHeartbeats 400000 in
private theorem frontThreeSixSixOrbitsPartAOk :
    checkOrbitsFast (1330 - 3) frontThreeSixSixSPos frontThreeSixSixSNeg frontThreeSixSixCaps frontThreeSixSixSqs
      frontThreeSixSixCols allRawVps frontThreeSixSixRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem frontThreeSixSixOrbitsPartBOk :
    checkOrbitsFast (1330 - 3) frontThreeSixSixSPos frontThreeSixSixSNeg frontThreeSixSixCaps frontThreeSixSixSqs
      frontThreeSixSixCols allRawVps frontThreeSixSixRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem frontThreeSixSixOrbitsPartCOk :
    checkOrbitsFast (1330 - 3) frontThreeSixSixSPos frontThreeSixSixSNeg frontThreeSixSixCaps frontThreeSixSixSqs
      frontThreeSixSixCols allRawVps frontThreeSixSixRepsPartC = true := by
  decide

private theorem frontThreeSixSixOrbitsOk :
    checkOrbitsFast (1330 - 3) frontThreeSixSixCert.sPos frontThreeSixSixCert.sNeg frontThreeSixSixCert.caps frontThreeSixSixCert.sqs
      frontThreeSixSixCert.cols allRawVps frontThreeSixSixCert.reps = true := by
  change checkOrbitsFast (1330 - 3) frontThreeSixSixSPos frontThreeSixSixSNeg frontThreeSixSixCaps frontThreeSixSixSqs
    frontThreeSixSixCols allRawVps frontThreeSixSixReps = true
  have hSplit : frontThreeSixSixReps = ((frontThreeSixSixRepsPartA ++ frontThreeSixSixRepsPartB) ++ frontThreeSixSixRepsPartC) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append frontThreeSixSixOrbitsPartAOk frontThreeSixSixOrbitsPartBOk) frontThreeSixSixOrbitsPartCOk)

set_option maxHeartbeats 400000 in
private theorem frontThreeSixSixWitnessOk :
    checkAllPatsQuad frontThreeSixSixTarget frontThreeSixSixCert.reps.length frontThreeSixSixCert.cols.length
      frontThreeSixSixCert.repsTree frontThreeSixSixCert.colsTree allRawVpsTree frontThreeSixSixCert.witGrid = true := by
  have hlenR : frontThreeSixSixCert.reps.length = 30 := rfl
  have hlenC : frontThreeSixSixCert.cols.length = 2 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad frontThreeSixSixTarget 30 2
    frontThreeSixSixRepsTree frontThreeSixSixColsTree allRawVpsTree frontThreeSixSixWitGrid = true
  decide

/-- `R(3, 6, 6) ≤ 1330` under the frontier hypotheses. -/
theorem ramsey_triangle_two_six_cliques_frontier (hFront : FrontierRamseyHypotheses) :
    RamseyUpperBound ![3, 6, 6] 1330 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 1330)
    (t := frontThreeSixSixTarget) (degCap := frontThreeSixSixDegCap) ?_
    (subBounds := frontThreeSixSixSubBounds) ?_ frontThreeSixSixCert
    159 618 618 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    frontThreeSixSixMetaOk frontThreeSixSixProfilesOk frontThreeSixSixOrbitsOk frontThreeSixSixWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hFront.twoColorSixSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorThreeFiveSix
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hFront.threeColorThreeFiveSix
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hFront.threeColorThreeFourSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hFront.twoColorFourSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hFront.twoColorSixSix
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hFront.twoColorFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hFront.threeColorThreeFourSix

end TruthMines.MulticolorRamsey
