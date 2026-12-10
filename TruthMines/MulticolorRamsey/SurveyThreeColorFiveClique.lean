import TruthMines.MulticolorRamsey.SubBoundReductions

/-!
# Survey-input Three-Color Five-Clique Cascade

The certificate and recurrence theorems state their numerical inputs in `SurveyRamseyHypotheses`.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

open scoped BigOperators

private def pubThreeFiveFiveTarget : Fin 3 → ℕ := ![3, 5, 5]

private def pubThreeFiveFiveDegCap : Fin 3 → ℕ := ![45, 156, 156]

private def pubThreeFiveFiveSubBounds : Fin 5 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 4, 5], 25)
  | ⟨1, _⟩ => (![3, 3, 5], 57)
  | ⟨2, _⟩ => (![2, 3, 5], 14)
  | ⟨3, _⟩ => (![2, 5, 5], 46)
  | ⟨4, _⟩ => (![2, 5, 4], 25)

private def pubThreeFiveFiveSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨101583823479, 0, 0, 0⟩, ⟨0, 8712957026, 0, 0⟩, ⟨0, 0, 8712957026, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 8712957026, 0, 0⟩, ⟨8712957026, 0, 1211639417, 0⟩, ⟨0, 1211639417, 1211639417, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 8712957026, 0⟩, ⟨0, 1211639417, 1211639417, 0⟩, ⟨8712957026, 1211639417, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeFiveFiveSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 8765177446, 8765177446, 0⟩, ⟨8765177446, 0, 7320884427, 0⟩, ⟨8765177446, 7320884427, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨8765177446, 0, 7320884427, 0⟩, ⟨0, 3887462106, 0, 0⟩, ⟨7320884427, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨8765177446, 7320884427, 0, 0⟩, ⟨7320884427, 0, 0, 0⟩, ⟨0, 0, 3887462106, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubThreeFiveFiveCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[], [⟨126405477, none, (some 0), (some 1), 24, 0, ⟨2, 4, 0, 0⟩⟩, ⟨1409879275, none, (some 1), (some 1), 56, 1, ⟨0, 6, 0, 0⟩⟩, ⟨106341884, (some 0), (some 1), (some 1), 13, 2, ⟨1, 6, 0, 0⟩⟩], [], []⟩, ⟨[], [], [⟨194783331, none, (some 0), none, 44, 3, ⟨2, 0, 0, 0⟩⟩, ⟨112277415, none, (some 0), (some 2), 24, 4, ⟨2, 0, 4, 0⟩⟩, ⟨105033144, none, (some 2), (some 0), 24, 4, ⟨4, 0, 2, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [⟨106955445, none, (some 1), (some 1), 55, 1, ⟨0, 6, 0, 0⟩⟩], [⟨6338879, (some 0), none, (some 1), 24, 0, ⟨1, 4, 0, 0⟩⟩], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def pubThreeFiveFiveSqs : Quad (List SqNat) := ⟨[⟨186428409, ⟨⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨500321, ⟨⟨⟨false, 0⟩, ⟨false, 16⟩, ⟨true, 16⟩, ⟨false, 0⟩⟩, ⟨⟨false, 16⟩, ⟨false, 11⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 16⟩, ⟨false, 0⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨11996643, ⟨⟨⟨false, 0⟩, ⟨false, 3⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨true, 3⟩, ⟨false, 0⟩, ⟨true, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨false, 2⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1327030, ⟨⟨⟨false, 0⟩, ⟨false, 4⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨true, 4⟩, ⟨false, 0⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 4⟩, ⟨false, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [⟨10619, ⟨⟨⟨false, 0⟩, ⟨false, 21⟩, ⟨true, 64⟩, ⟨false, 0⟩⟩, ⟨⟨true, 21⟩, ⟨false, 0⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨true, 2⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨200, ⟨⟨⟨false, 0⟩, ⟨false, 7⟩, ⟨false, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 7⟩, ⟨false, 0⟩, ⟨true, 42⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 42⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨107227, ⟨⟨⟨false, 10⟩, ⟨false, 1⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 1⟩, ⟨false, 12⟩, ⟨true, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨true, 4⟩, ⟨true, 5⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨54073, ⟨⟨⟨false, 32⟩, ⟨true, 25⟩, ⟨false, 9⟩, ⟨false, 0⟩⟩, ⟨⟨true, 25⟩, ⟨false, 4⟩, ⟨false, 7⟩, ⟨false, 0⟩⟩, ⟨⟨false, 9⟩, ⟨false, 7⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨70241, ⟨⟨⟨false, 48⟩, ⟨true, 7⟩, ⟨false, 20⟩, ⟨false, 0⟩⟩, ⟨⟨true, 7⟩, ⟨false, 24⟩, ⟨true, 8⟩, ⟨false, 0⟩⟩, ⟨⟨false, 20⟩, ⟨true, 8⟩, ⟨true, 14⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨73975, ⟨⟨⟨false, 0⟩, ⟨false, 6⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨4328, ⟨⟨⟨false, 47⟩, ⟨false, 64⟩, ⟨false, 19⟩, ⟨false, 0⟩⟩, ⟨⟨false, 64⟩, ⟨false, 39⟩, ⟨true, 31⟩, ⟨false, 0⟩⟩, ⟨⟨false, 19⟩, ⟨true, 31⟩, ⟨true, 32⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨13059, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨true, 50⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨false, 33⟩, ⟨false, 0⟩⟩, ⟨⟨false, 50⟩, ⟨true, 33⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨35944, ⟨⟨⟨false, 48⟩, ⟨true, 26⟩, ⟨false, 19⟩, ⟨false, 0⟩⟩, ⟨⟨true, 26⟩, ⟨false, 7⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 19⟩, ⟨false, 3⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [], []⟩

private def pubThreeFiveFiveCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def pubThreeFiveFiveReps : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

private def pubThreeFiveFiveRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 1, 1, 1, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨1, 1, 1, 1, 1, 1⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 1, 2, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 2, 2⟩) (.leaf ⟨1, 1, 2, 2, 1, 1⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 1, 1, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 1⟩) (.leaf ⟨1, 1, 1, 1, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)) (.leaf ⟨0, 1, 1, 1, 1, 1⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 1, 1, 1, 2, 1⟩)) (.node (.leaf ⟨0, 0, 1, 2, 0, 1⟩) (.leaf ⟨1, 1, 1, 1, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 1, 1⟩) (.leaf ⟨0, 1, 2, 1, 2, 1⟩)) (.node (.leaf ⟨0, 1, 1, 1, 1, 0⟩) (.leaf ⟨1, 1, 2, 2, 1, 2⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 1, 2, 2, 0⟩)) (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨1, 1, 1, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 1⟩)) (.leaf ⟨0, 1, 1, 1, 1, 2⟩)))))

private def pubThreeFiveFiveColsTree : BinLookup (Quad ℕ) := (.node (.leaf ⟨0, 1, 2, 3⟩) (.leaf ⟨0, 2, 1, 3⟩))

private def pubThreeFiveFiveWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x1230102ffff000001000000ffff0000ffffffffffff, 0x200120ffff000001220103ffff0000ffffffffffff, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x7000602040200000600050003020000040003000200, 0xc000b02092a00000b000a0009020000092709000800, 0⟩, ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0xa200b20092200000b220c20090a0000092009070807, 0x5200620032200000622072004220000032004200220, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x9260901080100000401030102010000ffffffffffff, 0xb010a01090300000601050103030000ffffffffffff, 0xc010b03092b00000701060304030000ffffffffffff, 0⟩, ⟨0xb2c0c260914000006060506030c000001060006ffff, 0x12001100100000000f000e000d00000006070507030d, 0x142614001300000012011101100100000b2d0c270915, 0⟩, ⟨0xa260b26092c00000706060c040c0000012d010cffff, 0x152115001310000012061106100600000b070a07090d, 0x11271227102700001721170016000000062d0727042d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x3210421022100000921090608060000ffffffffffff, 0x6230721042300000b230c21090b0000ffffffffffff, 0x5210621032300000a210b2109230000ffffffffffff, 0⟩, ⟨0x62c0726042c00000b060a06090c0000012c010dffff, 0x172017011601000012071107100700000707060d040d, 0x112612261026000015201501131100000a270b27092d, 0⟩, ⟨0x5260626032c00000c060b0c0934000000260126ffff, 0x112112211021000014201406130600000c070b0d0935, 0xe200f200d200000112012201020000005270627032d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x9280404ffff000009040304ffff000008040204ffff, 0xb040604ffff00000a040504ffff000009050305ffff, 0xc040704ffff00000b050605ffff000009290405ffff, 0⟩, ⟨0xb2e0608010800000c280508000800000912030effff, 0x12020f02060a000011020e02050a000010020d020310, 0x142812040b300000140211040c2a0000130210040917, 0⟩, ⟨0xa280708013000000b28060e010e0000092e040effff, 0x152412080b0a0000150211080a0a0000130d10080910, 0x112a172406300000122a1702072a0000102a16020430, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x130310050916000010030d03031100000913030fffff, 0x140311050c2b000011030e03050b00000c2905090009, 0x142912050b31000012030f03060b00000b2f06090109, 0⟩, ⟨0x150c110e0a140000110c0e0c051400000a120512ffff, 0x1a00190211100000190018000e100000110d0e0d0515, 0x1b001a04151000001a01190311110000150d110f0a15, 0⟩, ⟨0x1532120e0b140000120c0f0c061400000b120612ffff, 0x1b291a08141000001a06190c11160000140d11130c35, 0x1a351d02123700001d001c00171000001235170d0735, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x102b160304310000130c100909110000092f040fffff, 0x122b1703072b0000150311090a0b00000b29060f010f, 0x112b172506310000152512090b0b00000a2907090131, 0⟩, ⟨0x1234170c07340000140c11120c3400000b130613ffff, 0x1d011c01171100001a07190d11170000120d0f0d0615, 0x1a341d03123600001b281a09141100001533120f0b15, 0⟩, ⟨0x1134172e06360000142e12120b3600000c120712ffff, 0x1a2b1d0c123100001b061a1215160000142f12130b37, 0x19301c240f3000001a2a1d0d123000001135172f0637, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x3240924ffff000004240908ffff000002240808ffff, 0x6250b25ffff000007240c24ffff000004250909ffff, 0x5240a24ffff000006240b24ffff000003250925ffff, 0⟩, ⟨0x62e0b08012e000007280a0801100000042e090effff, 0x1722120a070a00001704110a061000001604100a0410, 0x112815220a2a0000122815040b2a00001028130f0930, 0⟩, ⟨0x5280c080028000006280b0e01280000032e0932ffff, 0x112414220c0a0000122414080b100000102413080937, 0xe221122052a00000f221222062a00000d2210220330, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1029130e093100001605100b04110000042f090fffff, 0x122915050b2b00001705110b0611000007290a090111, 0x112915230a2b00001723120b070b0000062f0b09012f, 0⟩, ⟨0x1232140e0b160000170e11140616000007320c32ffff, 0x1d041a0a121000001c0419100f100000170f11150617, 0x1a321b26153600001d051a0b121100001233140f0b17, 0⟩, ⟨0x1132142c0c140000172c12140714000006330b33ffff, 0x1a291b08143100001d0e1a1412160000122f15130b35, 0x192d1a27113700001c211d10173100000f2d122d0635, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xd231023033100001025130909360000032f0933ffff, 0xf231223062b0000122514090b11000006290b0f0129, 0xe231123052b0000112514230c0b000005290c090029, 0⟩, ⟨0xf2c122c06340000122e15120b34000006320b32ffff, 0x1c201d11173000001d0f1a1512170000172d12150715, 0x192c1a26113600001a281b09143000001133142d0c15, 0⟩, ⟨0xe2c112c05340000112e152c0a34000005320a32ffff, 0x19231a21113100001a241b2015300000112f152d0a35, 0x182019200e30000019221a20113000000e2d112d0535, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def pubThreeFiveFiveCert : FourVertexCertData :=
  { sPos := pubThreeFiveFiveSPos
    sNeg := pubThreeFiveFiveSNeg
    caps := pubThreeFiveFiveCaps
    sqs := pubThreeFiveFiveSqs
    cols := pubThreeFiveFiveCols
    reps := pubThreeFiveFiveReps
    repsTree := pubThreeFiveFiveRepsTree
    colsTree := pubThreeFiveFiveColsTree
    witGrid := pubThreeFiveFiveWitGrid }

private theorem pubThreeFiveFiveMetaOk :
    checkCertMeta 331 pubThreeFiveFiveTarget pubThreeFiveFiveDegCap pubThreeFiveFiveSubBounds pubThreeFiveFiveCert = true := by
  decide

private theorem pubThreeFiveFiveProfilesOk :
    checkProfilesQuad pubThreeFiveFiveCert.sPos pubThreeFiveFiveCert.sNeg 45 156 156 0
      (45 + 156 + 156 + 0 - (331 - 1)) = true := by
  change checkProfilesQuad pubThreeFiveFiveSPos pubThreeFiveFiveSNeg 45 156 156 0
    (45 + 156 + 156 + 0 - (331 - 1)) = true
  decide

private def pubThreeFiveFiveRepsPartA : List RawPat := [⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩]

private def pubThreeFiveFiveRepsPartB : List RawPat := [⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩]

private def pubThreeFiveFiveRepsPartC : List RawPat := [⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩]

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveFiveOrbitsPartAOk :
    checkOrbitsFast (331 - 3) pubThreeFiveFiveSPos pubThreeFiveFiveSNeg pubThreeFiveFiveCaps pubThreeFiveFiveSqs
      pubThreeFiveFiveCols allRawVps pubThreeFiveFiveRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveFiveOrbitsPartBOk :
    checkOrbitsFast (331 - 3) pubThreeFiveFiveSPos pubThreeFiveFiveSNeg pubThreeFiveFiveCaps pubThreeFiveFiveSqs
      pubThreeFiveFiveCols allRawVps pubThreeFiveFiveRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveFiveOrbitsPartCOk :
    checkOrbitsFast (331 - 3) pubThreeFiveFiveSPos pubThreeFiveFiveSNeg pubThreeFiveFiveCaps pubThreeFiveFiveSqs
      pubThreeFiveFiveCols allRawVps pubThreeFiveFiveRepsPartC = true := by
  decide

private theorem pubThreeFiveFiveOrbitsOk :
    checkOrbitsFast (331 - 3) pubThreeFiveFiveCert.sPos pubThreeFiveFiveCert.sNeg pubThreeFiveFiveCert.caps pubThreeFiveFiveCert.sqs
      pubThreeFiveFiveCert.cols allRawVps pubThreeFiveFiveCert.reps = true := by
  change checkOrbitsFast (331 - 3) pubThreeFiveFiveSPos pubThreeFiveFiveSNeg pubThreeFiveFiveCaps pubThreeFiveFiveSqs
    pubThreeFiveFiveCols allRawVps pubThreeFiveFiveReps = true
  have hSplit : pubThreeFiveFiveReps = ((pubThreeFiveFiveRepsPartA ++ pubThreeFiveFiveRepsPartB) ++ pubThreeFiveFiveRepsPartC) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append pubThreeFiveFiveOrbitsPartAOk pubThreeFiveFiveOrbitsPartBOk) pubThreeFiveFiveOrbitsPartCOk)

set_option maxHeartbeats 400000 in
private theorem pubThreeFiveFiveWitnessOk :
    checkAllPatsQuad pubThreeFiveFiveTarget pubThreeFiveFiveCert.reps.length pubThreeFiveFiveCert.cols.length
      pubThreeFiveFiveCert.repsTree pubThreeFiveFiveCert.colsTree allRawVpsTree pubThreeFiveFiveCert.witGrid = true := by
  have hlenR : pubThreeFiveFiveCert.reps.length = 30 := rfl
  have hlenC : pubThreeFiveFiveCert.cols.length = 2 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad pubThreeFiveFiveTarget 30 2
    pubThreeFiveFiveRepsTree pubThreeFiveFiveColsTree allRawVpsTree pubThreeFiveFiveWitGrid = true
  decide

/-- `R(3, 5, 5) ≤ 331` under the survey hypotheses. -/
theorem ramsey_triangle_two_five_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![3, 5, 5] 331 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 331)
    (t := pubThreeFiveFiveTarget) (degCap := pubThreeFiveFiveDegCap) ?_
    (subBounds := pubThreeFiveFiveSubBounds) ?_ pubThreeFiveFiveCert
    45 156 156 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    pubThreeFiveFiveMetaOk pubThreeFiveFiveProfilesOk pubThreeFiveFiveOrbitsOk pubThreeFiveFiveWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hSurvey.threeColorThreeFourFive
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeThreeFive
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) ramsey_triangle_five_clique
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFiveFive
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 1), (some 0)] (by decide) hSurvey.twoColorFourFive

private def pubFourFourFiveTarget : Fin 3 → ℕ := ![4, 4, 5]

private def pubFourFourFiveDegCap : Fin 3 → ℕ := ![156, 156, 228]

private def pubFourFourFiveSubBounds : Fin 8 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 4, 5], 25)
  | ⟨1, _⟩ => (![2, 3, 5], 14)
  | ⟨2, _⟩ => (![4, 2, 5], 25)
  | ⟨3, _⟩ => (![3, 3, 4], 30)
  | ⟨4, _⟩ => (![4, 4, 3], 77)
  | ⟨5, _⟩ => (![3, 4, 3], 30)
  | ⟨6, _⟩ => (![3, 4, 4], 77)
  | ⟨7, _⟩ => (![4, 4, 2], 18)

private def pubFourFourFiveSPos : Quad (Quad (Quad ℕ)) := ⟨⟨⟨251415856, 0, 645829031, 0⟩, ⟨0, 0, 1408086480, 0⟩, ⟨645829031, 1408086480, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 1408086480, 0⟩, ⟨0, 251415856, 645829031, 0⟩, ⟨1408086480, 645829031, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨645829031, 1408086480, 0, 0⟩, ⟨1408086480, 645829031, 0, 0⟩, ⟨0, 0, 2023409563, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubFourFourFiveSNeg : Quad (Quad (Quad ℕ)) := ⟨⟨⟨0, 1060242244, 0, 0⟩, ⟨1060242244, 1060242244, 0, 0⟩, ⟨0, 0, 1443281985, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨1060242244, 1060242244, 0, 0⟩, ⟨1060242244, 0, 0, 0⟩, ⟨0, 0, 1443281985, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 1443281985, 0⟩, ⟨0, 0, 1443281985, 0⟩, ⟨1443281985, 1443281985, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def pubFourFourFiveCaps : Quad (Quad (Quad (List CapNat))) := ⟨⟨⟨[⟨128116611, none, (some 0), (some 0), 23, 0, ⟨6, 0, 0, 0⟩⟩, ⟨28483879, (some 0), (some 0), (some 1), 13, 1, ⟨3, 4, 0, 0⟩⟩], [⟨440039018, none, (some 1), (some 1), 24, 2, ⟨0, 6, 0, 0⟩⟩, ⟨206683963, (some 0), (some 1), (some 2), 29, 3, ⟨1, 2, 4, 0⟩⟩], [⟨129635372, none, (some 2), (some 2), 76, 4, ⟨0, 0, 6, 0⟩⟩, ⟨75596540, (some 0), (some 1), (some 2), 29, 3, ⟨1, 2, 4, 0⟩⟩, ⟨33635889, (some 0), (some 2), (some 2), 29, 5, ⟨1, 0, 6, 0⟩⟩], []⟩, ⟨[], [], [⟨29153128, (some 0), (some 2), none, 76, 6, ⟨1, 0, 2, 0⟩⟩, ⟨18628782, (some 0), (some 2), (some 1), 29, 3, ⟨1, 4, 2, 0⟩⟩, ⟨79785651, (some 2), (some 0), (some 1), 29, 3, ⟨2, 4, 1, 0⟩⟩, ⟨9314391, (some 2), (some 1), (some 0), 29, 3, ⟨4, 2, 1, 0⟩⟩], []⟩, ⟨[], [], [⟨15620953, (some 0), (some 0), none, 24, 0, ⟨3, 0, 0, 0⟩⟩, ⟨34084812, (some 0), (some 1), (some 2), 29, 3, ⟨1, 2, 4, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [⟨2576005, (some 2), (some 2), (some 2), 17, 7, ⟨0, 0, 7, 0⟩⟩], []⟩, ⟨[], [], [], []⟩⟩, ⟨⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩⟩

private def pubFourFourFiveSqs : Quad (List SqNat) := ⟨[⟨152794, ⟨⟨⟨false, 0⟩, ⟨false, 10⟩, ⟨false, 12⟩, ⟨false, 0⟩⟩, ⟨⟨true, 10⟩, ⟨false, 0⟩, ⟨true, 5⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 5⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨896, ⟨⟨⟨false, 0⟩, ⟨false, 64⟩, ⟨false, 11⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 0⟩, ⟨false, 9⟩, ⟨false, 0⟩⟩, ⟨⟨true, 11⟩, ⟨true, 9⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨17529, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 8⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 8⟩, ⟨true, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨614243, ⟨⟨⟨false, 0⟩, ⟨false, 6⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨239786, ⟨⟨⟨false, 12⟩, ⟨true, 11⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨true, 11⟩, ⟨false, 4⟩, ⟨false, 4⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨false, 4⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨10, ⟨⟨⟨false, 64⟩, ⟨true, 8⟩, ⟨true, 18⟩, ⟨false, 0⟩⟩, ⟨⟨true, 8⟩, ⟨false, 25⟩, ⟨false, 23⟩, ⟨false, 0⟩⟩, ⟨⟨true, 18⟩, ⟨false, 23⟩, ⟨true, 11⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨7071, ⟨⟨⟨false, 25⟩, ⟨false, 48⟩, ⟨true, 37⟩, ⟨false, 0⟩⟩, ⟨⟨false, 48⟩, ⟨false, 16⟩, ⟨false, 7⟩, ⟨false, 0⟩⟩, ⟨⟨true, 37⟩, ⟨false, 7⟩, ⟨true, 18⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨6184, ⟨⟨⟨false, 48⟩, ⟨true, 10⟩, ⟨false, 6⟩, ⟨false, 0⟩⟩, ⟨⟨true, 10⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 0⟩⟩, ⟨⟨false, 6⟩, ⟨false, 2⟩, ⟨true, 10⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨78910, ⟨⟨⟨false, 0⟩, ⟨false, 24⟩, ⟨true, 14⟩, ⟨false, 0⟩⟩, ⟨⟨true, 24⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 14⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3082, ⟨⟨⟨false, 37⟩, ⟨true, 48⟩, ⟨false, 30⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 29⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 30⟩, ⟨false, 3⟩, ⟨true, 19⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨11509, ⟨⟨⟨false, 64⟩, ⟨false, 14⟩, ⟨true, 28⟩, ⟨false, 0⟩⟩, ⟨⟨false, 14⟩, ⟨false, 13⟩, ⟨false, 15⟩, ⟨false, 0⟩⟩, ⟨⟨true, 28⟩, ⟨false, 15⟩, ⟨true, 8⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨11227, ⟨⟨⟨false, 64⟩, ⟨false, 2⟩, ⟨true, 6⟩, ⟨false, 0⟩⟩, ⟨⟨false, 2⟩, ⟨false, 30⟩, ⟨false, 7⟩, ⟨false, 0⟩⟩, ⟨⟨true, 6⟩, ⟨false, 7⟩, ⟨true, 31⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], [], [⟨10760229, ⟨⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨687826, ⟨⟨⟨false, 0⟩, ⟨false, 4⟩, ⟨true, 3⟩, ⟨false, 0⟩⟩, ⟨⟨true, 4⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 0⟩⟩, ⟨⟨false, 3⟩, ⟨true, 3⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨2897, ⟨⟨⟨false, 0⟩, ⟨false, 12⟩, ⟨true, 7⟩, ⟨false, 0⟩⟩, ⟨⟨true, 12⟩, ⟨false, 0⟩, ⟨false, 7⟩, ⟨false, 0⟩⟩, ⟨⟨false, 7⟩, ⟨true, 7⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨820, ⟨⟨⟨false, 16⟩, ⟨true, 32⟩, ⟨false, 13⟩, ⟨false, 0⟩⟩, ⟨⟨true, 32⟩, ⟨false, 16⟩, ⟨false, 13⟩, ⟨false, 0⟩⟩, ⟨⟨false, 13⟩, ⟨false, 13⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1967, ⟨⟨⟨false, 41⟩, ⟨false, 0⟩, ⟨true, 48⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨true, 41⟩, ⟨false, 48⟩, ⟨false, 0⟩⟩, ⟨⟨true, 48⟩, ⟨false, 48⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨3825, ⟨⟨⟨false, 9⟩, ⟨true, 64⟩, ⟨false, 20⟩, ⟨false, 0⟩⟩, ⟨⟨true, 64⟩, ⟨false, 9⟩, ⟨false, 20⟩, ⟨false, 0⟩⟩, ⟨⟨false, 20⟩, ⟨false, 20⟩, ⟨true, 35⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩, ⟨1801217, ⟨⟨⟨false, 1⟩, ⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩⟩, ⟨⟨true, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩, ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩⟩⟩], []⟩

private def pubFourFourFiveCols : List (Quad ℕ) := [⟨0, 1, 2, 3⟩, ⟨1, 0, 2, 3⟩]

private def pubFourFourFiveReps : List RawPat := [⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 0, 0, 2, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 0, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 0, 2, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩]

private def pubFourFourFiveRepsTree : BinLookup RawPat := (.node (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 0, 1⟩) (.leaf ⟨0, 2, 2, 2, 2, 1⟩)) (.leaf ⟨0, 0, 1, 2, 0, 0⟩)) (.node (.leaf ⟨0, 0, 0, 2, 2, 2⟩) (.leaf ⟨0, 0, 2, 2, 0, 2⟩))) (.node (.node (.leaf ⟨0, 0, 0, 0, 2, 2⟩) (.leaf ⟨0, 0, 2, 0, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨0, 1, 2, 2, 1, 0⟩)))) (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 1, 1⟩) (.leaf ⟨2, 2, 2, 2, 2, 2⟩)) (.leaf ⟨0, 0, 1, 2, 1, 2⟩)) (.node (.leaf ⟨0, 0, 1, 0, 2, 2⟩) (.leaf ⟨0, 0, 2, 2, 1, 2⟩))) (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 2⟩) (.leaf ⟨0, 0, 2, 2, 0, 0⟩)) (.node (.leaf ⟨0, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 1, 2, 2, 2, 2⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 0, 2⟩) (.leaf ⟨0, 2, 2, 2, 2, 2⟩)) (.leaf ⟨0, 0, 1, 2, 0, 2⟩)) (.node (.leaf ⟨0, 0, 1, 0, 1, 2⟩) (.leaf ⟨0, 0, 2, 2, 1, 1⟩))) (.node (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨0, 0, 2, 1, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 1, 0, 2⟩) (.leaf ⟨0, 1, 2, 2, 1, 2⟩)))) (.node (.node (.node (.leaf ⟨0, 0, 0, 0, 1, 2⟩) (.leaf ⟨0, 0, 1, 2, 2, 2⟩)) (.node (.leaf ⟨0, 0, 1, 1, 0, 0⟩) (.leaf ⟨0, 0, 2, 2, 2, 2⟩))) (.node (.node (.leaf ⟨0, 0, 0, 1, 2, 2⟩) (.leaf ⟨0, 0, 2, 2, 0, 1⟩)) (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨0, 2, 2, 2, 2, 0⟩))))))

private def pubFourFourFiveColsTree : BinLookup (Quad ℕ) := (.node (.leaf ⟨0, 1, 2, 3⟩) (.leaf ⟨1, 0, 2, 3⟩))

private def pubFourFourFiveWitGrid : Quad (Quad (Quad (Quad ℕ))) := ⟨⟨⟨⟨0x400030201020000030002000002000001000000ffff, 0x7000602030400000600050002040000030102010003, 0x8000704040400000701060303050000040103030103, 0⟩, ⟨0xa00090203080000090005290208000003060206000c, 0xf000e020d0200000e0002350c0200000d000c000b00, 0x1300120211020000120006290e29000011000e2b1000, 0⟩, ⟨0x14000a08040800000a06090c030e00000406030c010c, 0x15001234110a0000123209320e32000011070e341007, 0x1b001a02180200001a00190017020000180017001600, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x11010e2a100100000d010c010b01000003070207000d, 0x120106280e2800000e0102340c030000090105280209, 0x13011203110300000f010e030d0300000a0109030309, 0⟩, ⟨0x122409240e2400000e06022b0c0c0000060605060212, 0x1124032a0d240000102400300b2400000e07022a0c0d, 0x13240a240f2400001125032b0d250000122509250e25, 0⟩, ⟨0x1506122a111400000f060e0c0d0c00000706060c0312, 0x152807280f280000113203340d2e00001207062e0e2e, 0x1e001a2a1d2200001d0017301c0000001a071907170d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x180117011601000011060e35100600000407030d010d, 0x1a01190117030000123309330e3300000a07090d030f, 0x1b011a031803000015011235110b000014010a090409, 0⟩, ⟨0x1a061906170c00001206062f0e2f00000707060d0313, 0x1d0117311c010000113303350d2f00000f070e0d0d0d, 0x1e011a2b1d230000152907290f2900001507122b1115, 0⟩, ⟨0x1b061a0c180c00001306120c110c0000080607120412, 0x1e061a341d2c000013320a320f3200001307120d110d, 0x210020001f0000001e071a351d2d00001b071a0d180d, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x11040d04030a00000e270c04020a000010040b040010, 0x12040e040904000006260232052600000e260c05020b, 0x13040f040a04000012050e050905000011050d05030b, 0⟩, ⟨0x12210e080608000009210229050800000e210c0e0214, 0x112110210e0a00000327002d022700000d210b210c10, 0x13211123122300000a210329092300000f210d230e23, 0⟩, ⟨0x15080f080708000012270e0e060e000011120d0e0314, 0x15261134120a000007260332062c00000f260d2c0e2c, 0x1e021d021a0a00001a27172d190a00001d201c021710, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0xf200d220e2200000d200b200c1100000e200c0f0215, 0xa200328092200000326002c02260000092002280509, 0x1320112212220000112010200e0b000012200e090609, 0⟩, ⟨0x7200324062200000321002302210000062002240520, 0x4200122032200000120ffff00200000032000220220, 0x8200424072400000421012303230000072103250623, 0⟩, ⟨0x1520112a12140000112710270e14000012120e120912, 0x142004280a2800000426012c032c00000a26032e092c, 0x1b2018221a22000018201620172000001a2017221915, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1d211c03171100000f270d2d0e2d000011130d0f0315, 0x1a26172c190b000007270333062d000012260e0f060f, 0x1e031d031a0b000015271135120b000015090f090709, 0⟩, ⟨0x1a211723191400000a27032f092d000012130e130913, 0x18211621172100000427012d032d0000112610260e15, 0x1b2118231a230000142104290a2900001521112b1215, 0⟩, ⟨0x1e0c1d0c1a1400001327112d122d000013120f120a12, 0x1b26182c1a2c000008260432073200001326112c122c, 0x21201f20201000001b27182d1a2d00001e0d1d0d1a15, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0x18041108040a000017040e3703100000160410080110, 0x1a0412360a0a0000190409360910000017050e360311, 0x1b041504140400001a0512370a0b000018051109040b, 0⟩, ⟨0x1a081208070a00001908063106100000170e0e310316, 0x1d0411360f0a0000172f03370e1000001c040d310d10, 0x1e04152b150a00001a29072b122900001d250f2b1117, 0⟩, ⟨0x1b081308080800001a0e120e07140000180e110e0414, 0x1e081334130a00001a320a34121000001d2e0f341110, 0x21021e0a1b0a000020021a371a1000001f021d301810, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1d240f2a111600001c050d300d110000170f0e300317, 0x1a28072a12280000172e03360e110000190906300611, 0x1e05152a150b00001d0511370f0b00001a091209070b, 0⟩, ⟨0x1a240a2a12160000172503310e160000191209300916, 0x1824042a112800001624013010280000172403300e17, 0x1b241424152400001825042b112900001a250a2b1217, 0⟩, ⟨0x1e0e132a131400001d0e11300f1400001a1212300a14, 0x1b28082813280000182e0434112e00001a2e0734122e, 0x21221b2a1e1000001f2218301d100000200d1a301a17, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0x1f031d31181100001d2f0f3511110000180f110f0415, 0x20031a361a1100001a330a35121100001a0f120f0715, 0x21031e0b1b0b00001e091335130b00001b0913090809, 0⟩, ⟨0x200c1a311a1600001a2f0735122f00001a1312310a15, 0x1f2318311d110000182f0435112f00001d0f11310f15, 0x21231b2b1e1100001b290829132900001e0f132b1315, 0⟩, ⟨0x210c1e141b1400001e121535151400001b1215121412, 0x212c1b341e1600001b321432153200001e1315341515, 0x2200213021100000212d1b351e170000210d1e151b15, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩⟩

private def pubFourFourFiveCert : FourVertexCertData :=
  { sPos := pubFourFourFiveSPos
    sNeg := pubFourFourFiveSNeg
    caps := pubFourFourFiveCaps
    sqs := pubFourFourFiveSqs
    cols := pubFourFourFiveCols
    reps := pubFourFourFiveReps
    repsTree := pubFourFourFiveRepsTree
    colsTree := pubFourFourFiveColsTree
    witGrid := pubFourFourFiveWitGrid }

private theorem pubFourFourFiveMetaOk :
    checkCertMeta 496 pubFourFourFiveTarget pubFourFourFiveDegCap pubFourFourFiveSubBounds pubFourFourFiveCert = true := by
  decide

private theorem pubFourFourFiveProfilesOk :
    checkProfilesQuad pubFourFourFiveCert.sPos pubFourFourFiveCert.sNeg 156 156 228 0
      (156 + 156 + 228 + 0 - (496 - 1)) = true := by
  change checkProfilesQuad pubFourFourFiveSPos pubFourFourFiveSNeg 156 156 228 0
    (156 + 156 + 228 + 0 - (496 - 1)) = true
  decide

private def pubFourFourFiveRepsPartA : List RawPat := [⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 0, 0, 2, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 0, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩]

private def pubFourFourFiveRepsPartB : List RawPat := [⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 0, 2, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩]

private def pubFourFourFiveRepsPartC : List RawPat := [⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩]

set_option maxHeartbeats 400000 in
private theorem pubFourFourFiveOrbitsPartAOk :
    checkOrbitsFast (496 - 3) pubFourFourFiveSPos pubFourFourFiveSNeg pubFourFourFiveCaps pubFourFourFiveSqs
      pubFourFourFiveCols allRawVps pubFourFourFiveRepsPartA = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubFourFourFiveOrbitsPartBOk :
    checkOrbitsFast (496 - 3) pubFourFourFiveSPos pubFourFourFiveSNeg pubFourFourFiveCaps pubFourFourFiveSqs
      pubFourFourFiveCols allRawVps pubFourFourFiveRepsPartB = true := by
  decide

set_option maxHeartbeats 400000 in
private theorem pubFourFourFiveOrbitsPartCOk :
    checkOrbitsFast (496 - 3) pubFourFourFiveSPos pubFourFourFiveSNeg pubFourFourFiveCaps pubFourFourFiveSqs
      pubFourFourFiveCols allRawVps pubFourFourFiveRepsPartC = true := by
  decide

private theorem pubFourFourFiveOrbitsOk :
    checkOrbitsFast (496 - 3) pubFourFourFiveCert.sPos pubFourFourFiveCert.sNeg pubFourFourFiveCert.caps pubFourFourFiveCert.sqs
      pubFourFourFiveCert.cols allRawVps pubFourFourFiveCert.reps = true := by
  change checkOrbitsFast (496 - 3) pubFourFourFiveSPos pubFourFourFiveSNeg pubFourFourFiveCaps pubFourFourFiveSqs
    pubFourFourFiveCols allRawVps pubFourFourFiveReps = true
  have hSplit : pubFourFourFiveReps = ((pubFourFourFiveRepsPartA ++ pubFourFourFiveRepsPartB) ++ pubFourFourFiveRepsPartC) := rfl
  rw [hSplit]
  exact (checkOrbitsFast_append (checkOrbitsFast_append pubFourFourFiveOrbitsPartAOk pubFourFourFiveOrbitsPartBOk) pubFourFourFiveOrbitsPartCOk)

set_option maxHeartbeats 400000 in
private theorem pubFourFourFiveWitnessOk :
    checkAllPatsQuad pubFourFourFiveTarget pubFourFourFiveCert.reps.length pubFourFourFiveCert.cols.length
      pubFourFourFiveCert.repsTree pubFourFourFiveCert.colsTree allRawVpsTree pubFourFourFiveCert.witGrid = true := by
  have hlenR : pubFourFourFiveCert.reps.length = 35 := rfl
  have hlenC : pubFourFourFiveCert.cols.length = 2 := rfl
  rw [hlenR, hlenC]
  change checkAllPatsQuad pubFourFourFiveTarget 35 2
    pubFourFourFiveRepsTree pubFourFourFiveColsTree allRawVpsTree pubFourFourFiveWitGrid = true
  decide

/-- `R(4, 4, 5) ≤ 496` under the survey hypotheses. -/
theorem ramsey_two_four_cliques_five_clique_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![4, 4, 5] 496 := by
  refine ramseyUpperBound_of_fourVertexCert (Or.inl rfl) (by decide : 4 ≤ 496)
    (t := pubFourFourFiveTarget) (degCap := pubFourFourFiveDegCap) ?_
    (subBounds := pubFourFourFiveSubBounds) ?_ pubFourFourFiveCert
    156 156 228 0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    pubFourFourFiveMetaOk pubFourFourFiveProfilesOk pubFourFourFiveOrbitsOk pubFourFourFiveWitnessOk
  · intro col; fin_cases col
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 1), (some 0), (some 2)] (by decide) hSurvey.threeColorThreeFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorFourFourFour
  · intro j; fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) hSurvey.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![none, (some 0), (some 1)] (by decide) ramsey_triangle_five_clique
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), none, (some 1)] (by decide) hSurvey.twoColorFourFive
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) hSurvey.threeColorThreeThreeFour
    · exact ramseyUpperBound_of_colorCollapse ![(some 1), (some 2), (some 0)] (by decide) (ramsey_three_four_four_from_thirty hSurvey.threeColorThreeThreeFour)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 2), (some 1)] (by decide) hSurvey.threeColorThreeThreeFour
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), (some 2)] (by decide) (ramsey_three_four_four_from_thirty hSurvey.threeColorThreeThreeFour)
    · exact ramseyUpperBound_of_colorCollapse ![(some 0), (some 1), none] (by decide) ramsey_two_four_cliques

/-- `R(4, 5, 5) ≤ 1321` under the survey hypotheses. -/
theorem ramsey_four_clique_two_five_cliques_survey (hSurvey : SurveyRamseyHypotheses) :
    RamseyUpperBound ![4, 5, 5] 1321 := by
  have hLeft := ramsey_triangle_two_five_cliques_survey hSurvey
  have hRight := ramsey_two_four_cliques_five_clique_survey hSurvey
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 1 + (∑ i : Fin 3, ![331, 496, 496] i) - 3 ≤ 1321) ?_
  refine ramseyUpperBound_parity_recurrence (r := 3) (t := ![4, 5, 5])
    (B := ![331, 496, 496]) ?_ (fun i => by fin_cases i <;> decide) 1 (by decide) (by decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide) hLeft
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide) hRight
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide) hRight

end TruthMines.MulticolorRamsey
