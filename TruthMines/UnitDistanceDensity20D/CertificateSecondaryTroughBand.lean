import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
secondary spectral trough `[2288186 / 65536, 4864444 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certSecondaryTroughBandStart : Nat := 2288186

def certSecondaryTroughBandEnd : Nat := 4864444

private def certSecondaryTroughBandEntrySteps : List Nat := [
  584, 585, 587, 588, 590, 591, 592, 594, 595, 596, 597, 599, 600, 601, 602, 603,
  604, 605, 606, 606, 607, 608, 609, 609, 610, 611, 611, 612, 612, 613, 613, 613,
  614, 614, 614, 614, 615, 615, 615, 615, 615, 615, 615, 614, 614, 614, 614, 613,
  613, 613, 612, 612, 612, 611, 611, 610, 609, 609, 608, 607, 607, 606, 605, 604,
  604, 603, 602, 601, 600, 599, 598, 597, 596, 595, 594, 593, 591, 590, 589, 588,
  587, 585, 584, 583, 582, 580, 579, 578, 576, 575, 574, 572, 571, 569, 568, 566,
  565, 564, 562, 561, 559, 558, 556, 555, 553, 552, 550, 549, 547, 545, 544, 542,
  541, 539, 538, 536, 535, 533, 532, 530, 529, 527, 526, 524, 522, 521, 519, 518,
  516, 515, 513, 512, 510, 509, 508, 506, 505, 503, 502, 500, 499, 498, 496, 495,
  493, 492, 491, 489, 488, 487, 486, 484, 483, 482, 481, 479, 478, 477, 476, 475,
  473, 472, 471, 470, 469, 468, 467, 466, 465, 464, 463, 462, 461, 460, 459, 458,
  457, 456, 455, 454, 454, 453, 452, 451, 451, 450, 449, 448, 448, 447, 446, 446,
  445, 444, 444, 443, 443, 442, 442
]

private def certSecondaryTroughBandEntryMidSteps : List Nat := [
  441, 441, 440, 440, 439, 439, 439, 438, 438, 438, 437, 437, 437, 436, 436, 436,
  436, 436, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435,
  435, 435, 435, 435, 435, 435, 436, 436, 436, 436, 436, 437, 437, 437, 437, 438,
  438, 438, 439, 439, 439, 440, 440, 440, 441, 441, 442, 442, 443, 443, 444, 444,
  445, 445, 446, 446, 447, 447, 448, 448, 449, 450, 450, 451, 452, 452, 453, 454,
  454, 455, 456, 456, 457, 458, 459, 459, 460, 461, 462, 462, 463, 464, 465, 466,
  466, 467, 468, 469, 470, 471, 471, 472, 473, 474, 475, 476, 476, 477, 478, 479,
  480, 481, 482, 483, 483, 484, 485, 486, 487, 488, 489, 490, 490, 491, 492, 493,
  494, 495, 496, 497, 497, 498, 499, 500, 501, 502, 503, 503, 504, 505, 506, 507,
  508, 508, 509, 510, 511, 512, 512, 513, 514, 515, 515, 516, 517, 518, 518, 519,
  520, 521, 521, 522, 523, 523, 524, 525, 525, 526, 527, 527, 528, 528, 529, 530,
  530, 531, 531, 532, 533, 533, 534, 534, 535, 535, 536, 536, 537, 537, 538, 538,
  538, 539, 539, 540, 540, 541, 541
]

private def certSecondaryTroughBandInitialSteps : List Nat := [
  541, 542, 542, 542, 543, 543, 544, 544, 544, 545, 545, 545, 545, 546, 546, 546,
  547, 547, 547, 547, 548, 548, 548, 548, 549, 549, 549, 549, 549, 550, 550, 550,
  550, 551, 551, 551, 551, 551, 552, 552, 552, 552, 552, 552, 553, 553, 553, 553,
  553, 554, 554, 554, 554, 555, 555, 555, 555, 555, 556, 556, 556, 556, 557, 557,
  557, 557, 558, 558, 558, 559, 559, 559, 559, 560, 560, 560, 561, 561, 562, 562,
  562, 563, 563, 564, 564, 564, 565, 565, 566, 566, 567, 567, 568, 568, 569, 569,
  570, 571, 571, 572, 572, 573, 574, 574, 575, 576, 576, 577, 578, 579, 579, 580,
  581, 582, 583, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595,
  596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 607, 608, 609, 610, 611, 612,
  614, 615, 616, 617, 619, 620, 621, 623, 624, 625, 626, 628, 629, 630, 632, 633,
  635, 636, 637, 639, 640, 641, 643, 644, 646, 647, 648, 650, 651, 652, 654, 655,
  657, 658, 659, 661, 662, 663, 665, 666, 667, 669, 670, 671, 673, 674, 675, 676,
  678, 679, 680, 681, 682, 684, 685, 686
]

private def certSecondaryTroughBandInitialMidSteps : List Nat := [
  687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 697, 698, 699, 700, 700,
  701, 702, 702, 703, 703, 704, 704, 705, 705, 706, 706, 706, 706, 707, 707, 707,
  707, 707, 707, 707, 707, 706, 706, 706, 706, 705, 705, 705, 704, 704, 703, 703,
  702, 701, 701, 700, 699, 698, 697, 696, 695, 694, 693, 692, 691, 690, 689, 687,
  686, 685, 683, 682, 680, 679, 677, 676, 674, 673, 671, 669, 667, 666, 664, 662,
  660, 658, 656, 654, 652, 650, 648, 646, 644, 642, 640, 638, 635, 633, 631, 629,
  627, 624, 622, 620, 617, 615, 613, 610, 608, 606, 603, 601, 598, 596, 594, 591,
  589, 586, 584, 582, 579, 577, 574, 572, 570, 567, 565, 562, 560, 558, 555, 553,
  551, 548, 546, 544, 541, 539, 537, 534, 532, 530, 528, 526, 523, 521, 519, 517,
  515, 513, 511, 509, 507, 505, 503, 501, 499, 497, 496, 494, 492, 490, 489, 487,
  485, 484, 482, 481, 479, 478, 476, 475, 473, 472, 471, 469, 468, 467, 466, 465,
  464, 462, 461, 460, 460, 459, 458, 457, 456, 455, 455, 454, 453, 453, 452, 452,
  451, 451, 451, 450, 450, 450, 450
]

private def certSecondaryTroughBandLowerSteps : List Nat := [
  449, 449, 449, 449, 449, 449, 450, 450, 450, 450, 450, 451, 451, 452, 452, 453,
  453, 454, 454, 455, 456, 457, 457, 458, 459, 460, 461, 462, 464, 465, 466, 467,
  469, 470, 472, 473, 475, 476, 478, 480, 482, 483, 485, 487, 489, 491, 493, 495,
  498, 500, 502, 505, 507, 509, 512, 514, 517, 520, 522, 525, 528, 531, 534, 537,
  540, 543, 546, 549, 552, 556, 559, 562, 566, 569, 573, 576, 580, 584, 587, 591,
  595, 599, 603, 607, 611, 615, 619, 623, 627, 631, 635, 639, 644, 648, 652, 657,
  661, 666, 670, 675, 679, 684, 688, 693, 697, 702, 707, 711, 716, 721, 725, 730,
  735, 739, 744, 749, 753, 758, 763, 767, 772, 776, 781, 786, 790, 795, 799, 804,
  808, 812, 817, 821, 825, 829, 833, 837, 841, 845, 849, 853, 857, 860, 864, 868,
  871, 874, 878, 881, 884, 887, 889, 892, 895, 897, 900, 902, 904, 906, 908, 910,
  912, 913, 915, 916, 917, 918, 919, 920, 920, 920, 921, 921, 920, 920, 920, 919,
  918, 918, 917, 915, 914, 913, 911, 909, 907, 905, 903, 901, 899, 896, 893, 891,
  888, 885, 881, 878, 875, 871, 867, 864
]

private def certSecondaryTroughBandLowerMidSteps : List Nat := [
  860, 856, 852, 847, 843, 839, 834, 830, 825, 820, 816, 811, 806, 801, 796, 790,
  785, 780, 775, 769, 764, 759, 753, 747, 742, 736, 731, 725, 719, 714, 708, 702,
  697, 691, 685, 680, 674, 668, 662, 657, 651, 645, 640, 634, 628, 623, 617, 612,
  606, 601, 595, 590, 584, 579, 574, 568, 563, 558, 553, 548, 542, 537, 532, 528,
  523, 518, 513, 508, 504, 499, 494, 490, 485, 481, 477, 472, 468, 464, 460, 456,
  452, 448, 444, 440, 437, 433, 429, 426, 422, 419, 415, 412, 409, 406, 402, 399,
  396, 394, 391, 388, 385, 382, 380, 377, 375, 372, 370, 368, 366, 364, 361, 359,
  357, 356, 354, 352, 350, 349, 347, 346, 344, 343, 342, 340, 339, 338, 337, 336,
  335, 334, 334, 333, 332, 332, 331, 331, 330, 330, 330, 330, 330, 330, 330, 330,
  330, 330, 330, 331, 331, 331, 332, 332, 333, 334, 335, 336, 336, 337, 339, 340,
  341, 342, 344, 345, 346, 348, 350, 351, 353, 355, 357, 359, 361, 363, 365, 368,
  370, 373, 375, 378, 380, 383, 386, 389, 392, 395, 398, 401, 405, 408, 412, 415,
  419, 423, 426, 430, 434, 438, 442
]

private def certSecondaryTroughBandCentralSteps : List Nat := [
  447, 451, 455, 460, 464, 469, 474, 479, 483, 488, 494, 499, 504, 509, 515, 520,
  526, 531, 537, 543, 549, 555, 561, 567, 573, 580, 586, 593, 599, 606, 613, 619,
  626, 633, 640, 647, 654, 662, 669, 676, 684, 691, 699, 706, 714, 722, 729, 737,
  745, 753, 761, 769, 777, 785, 793, 801, 809, 817, 825, 833, 841, 849, 857, 865,
  873, 881, 889, 896, 904, 912, 920, 927, 935, 942, 950, 957, 964, 971, 978, 985,
  991, 998, 1004, 1011, 1017, 1023, 1028, 1034, 1039, 1045, 1050, 1054, 1059, 1063, 1067, 1071,
  1075, 1078, 1082, 1085, 1087, 1090, 1092, 1094, 1095, 1097, 1098, 1098, 1099, 1098, 1098, 1097,
  1097, 1095, 1094, 1092, 1090, 1088, 1085, 1082, 1079, 1076, 1072, 1068, 1064, 1060, 1055, 1050,
  1045, 1040, 1034, 1028, 1023, 1016, 1010, 1003, 997, 990, 983, 976, 968, 961, 953, 945,
  937, 929, 921, 913, 905, 896, 888, 879, 871, 862, 853, 844, 836, 827, 818, 809,
  800, 791, 782, 773, 764, 756, 747, 738, 729, 720, 711, 703, 694, 685, 677, 668,
  659, 651, 643, 634, 626, 618, 610, 601, 594, 586, 578, 570, 562, 555, 547, 540,
  532, 525, 518, 511, 504, 497, 490
]

private def certSecondaryTroughBandCentralMidSteps : List Nat := [
  483, 477, 470, 463, 457, 451, 445, 438, 432, 426, 421, 415, 409, 404, 398, 393,
  387, 382, 377, 372, 367, 362, 357, 353, 348, 343, 339, 335, 330, 326, 322, 318,
  314, 310, 306, 303, 299, 295, 292, 289, 285, 282, 279, 276, 273, 270, 267, 264,
  261, 259, 256, 254, 251, 249, 247, 244, 242, 240, 238, 236, 234, 233, 231, 229,
  227, 226, 224, 223, 222, 220, 219, 218, 217, 216, 215, 214, 213, 212, 212, 211,
  211, 210, 210, 209, 209, 209, 208, 208, 208, 208, 208, 208, 208, 208, 209, 209,
  209, 210, 210, 211, 211, 212, 213, 214, 214, 215, 216, 217, 219, 220, 221, 222,
  224, 225, 227, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 251, 253,
  256, 258, 261, 264, 267, 270, 273, 276, 279, 282, 286, 289, 293, 296, 300, 304,
  308, 312, 316, 320, 324, 328, 333, 337, 342, 347, 351, 356, 361, 366, 372, 377,
  382, 388, 393, 399, 405, 411, 417, 423, 430, 436, 442, 449, 456, 463, 470, 477,
  484, 491, 499, 506, 514, 522, 530, 538, 546, 554, 562, 571, 580, 588, 597, 606,
  615, 624, 634, 643, 653, 662, 672, 682
]

private def certSecondaryTroughBandUpperMidSteps : List Nat := [
  692, 702, 712, 723, 733, 743, 754, 764, 775, 786, 797, 808, 819, 830, 841, 852,
  863, 874, 885, 896, 908, 919, 930, 941, 952, 964, 975, 986, 997, 1008, 1018, 1029,
  1040, 1050, 1060, 1071, 1081, 1091, 1100, 1110, 1119, 1128, 1137, 1146, 1154, 1162, 1170, 1177,
  1185, 1192, 1198, 1204, 1210, 1216, 1221, 1226, 1230, 1234, 1238, 1241, 1244, 1246, 1248, 1250,
  1251, 1251, 1251, 1250, 1249, 1248, 1246, 1243, 1240, 1237, 1234, 1229, 1225, 1220, 1215, 1209,
  1203, 1197, 1190, 1183, 1175, 1168, 1160, 1151, 1142, 1134, 1124, 1115, 1105, 1095, 1085, 1075,
  1064, 1054, 1043, 1032, 1021, 1009, 998, 987, 975, 963, 952, 940, 928, 916, 904, 892,
  881, 869, 857, 845, 833, 821, 809, 798, 786, 774, 763, 751, 740, 729, 717, 706,
  695, 684, 673, 663, 652, 641, 631, 621, 610, 600, 590, 581, 571, 561, 552, 542,
  533, 524, 515, 506, 497, 489, 480, 472, 464, 456, 448, 440, 432, 424, 417, 409,
  402, 395, 388, 381, 374, 368, 361, 355, 348, 342, 336, 330, 324, 318, 313, 307,
  302, 296, 291, 286, 281, 276, 271, 266, 261, 257, 252, 248, 244, 239, 235, 231,
  227, 223, 219, 215, 212, 208, 204
]

private def certSecondaryTroughBandUpperSteps : List Nat := [
  201, 198, 194, 191, 188, 185, 182, 179, 176, 173, 170, 167, 165, 162, 160, 157,
  155, 152, 150, 148, 145, 143, 141, 139, 137, 135, 133, 132, 130, 128, 126, 125,
  123, 122, 120, 119, 117, 116, 114, 113, 112, 111, 110, 108, 107, 106, 106, 105,
  104, 103, 102, 101, 100, 100, 99, 98, 98, 97, 97, 96, 96, 95, 95, 95,
  94, 94, 94, 94, 94, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94,
  94, 95, 95, 95, 96, 96, 97, 97, 98, 98, 99, 100, 100, 101, 102, 103,
  104, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 122,
  123, 125, 127, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 151, 153,
  155, 158, 160, 163, 166, 168, 171, 174, 177, 180, 183, 186, 189, 193, 196, 200,
  203, 207, 210, 214, 218, 222, 226, 230, 234, 238, 243, 247, 252, 256, 261, 266,
  271, 276, 281, 286, 291, 297, 303, 308, 314, 320, 326, 332, 338, 345, 351, 358,
  364, 371, 378, 385, 393, 400, 408, 415, 423, 431, 439, 447, 456, 464, 473, 482,
  491, 500, 509, 519, 528, 538, 548, 558
]

private def certSecondaryTroughBandOuterSteps : List Nat := [
  568, 579, 589, 600, 611, 622, 633, 644, 656, 668, 679, 691, 703, 716, 728, 741,
  753, 766, 779, 792, 805, 818, 832, 845, 859, 873, 886, 900, 914, 928, 942, 956,
  970, 984, 999, 1013, 1027, 1041, 1055, 1069, 1083, 1097, 1110, 1124, 1137, 1150, 1164, 1176,
  1189, 1202, 1214, 1226, 1237, 1249, 1260, 1270, 1281, 1291, 1300, 1309, 1318, 1326, 1334, 1341,
  1348, 1354, 1360, 1365, 1370, 1374, 1377, 1380, 1383, 1384, 1385, 1385, 1384, 1383, 1381, 1379,
  1376, 1372, 1368, 1363, 1357, 1352, 1345, 1338, 1331, 1323, 1314, 1305, 1296, 1286, 1276, 1265,
  1254, 1243, 1231, 1219, 1206, 1194, 1181, 1168, 1155, 1141, 1127, 1113, 1099, 1085, 1071, 1057,
  1042, 1028, 1013, 998, 984, 969, 955, 940, 925, 911, 896, 882, 868, 853, 839, 825,
  811, 797, 784, 770, 756, 743, 730, 717, 704, 691, 679, 666, 654, 642, 630, 618,
  606, 595, 583, 572, 561, 550, 540, 529, 519, 509, 499, 489, 479, 470, 461, 452,
  443, 434, 425, 417, 408, 400, 392, 384, 376, 369, 361, 354, 347, 340, 333, 326,
  319, 313, 306, 300, 294, 288, 282, 276, 271, 265, 260, 254, 249, 244, 239, 234,
  229, 224, 220, 215, 211, 207, 202
]

private def certSecondaryTroughBandFinalSteps : List Nat := [
  198, 194, 190, 186, 183, 179, 175, 172, 168, 165, 161, 158, 155, 152, 149, 146,
  143, 140, 137, 135, 132, 129, 127, 124, 122, 119, 117, 115, 113, 110, 108, 106,
  104, 102, 100, 99, 97, 95, 93, 91, 90, 88, 87, 85, 84, 82, 81, 79,
  78, 76, 75, 74, 73, 72, 71, 69, 68, 67, 66, 65, 64, 63, 62, 62,
  61, 60, 59, 58, 58, 57, 56, 56, 55, 54, 54, 54, 53, 52, 52, 51,
  51, 51, 50, 50, 49, 49, 49, 48, 49, 48, 48, 48, 48, 48, 48, 47,
  48, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 49,
  49, 50, 50, 50, 51, 51, 52, 52, 52, 53, 53, 54, 55, 55, 56, 56,
  57, 58, 59, 59, 60, 61, 62, 63, 64, 65, 65, 66, 67, 68, 70, 71,
  72, 73, 74, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 90, 92, 93,
  95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 116, 118, 120, 123, 125, 128,
  130, 133, 136, 138, 141, 144, 147, 150, 153, 156, 160, 163, 166, 170, 173, 177,
  181, 185, 189, 193, 197, 201, 205, 209
]
def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandCentralMidSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandOuterSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_entry_valid :
    checkBandChain20D cert20DGlobal 2288186 2505244 certSecondaryTroughBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 2505244 2694920 certSecondaryTroughBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain20D cert20DGlobal 2694920 2930644 certSecondaryTroughBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 2930644 3169404 certSecondaryTroughBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lower_valid :
    checkBandChain20D cert20DGlobal 3169404 3443186 certSecondaryTroughBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 3443186 3635944 certSecondaryTroughBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain20D cert20DGlobal 3635944 3959174 certSecondaryTroughBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 3959174 4090748 certSecondaryTroughBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 4090748 4410890 certSecondaryTroughBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_upper_valid :
    checkBandChain20D cert20DGlobal 4410890 4486828 certSecondaryTroughBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_outer_valid :
    checkBandChain20D cert20DGlobal 4486828 4827168 certSecondaryTroughBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain20D cert20DGlobal 4827168 4864444 certSecondaryTroughBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certSecondaryTroughBand_valid :
    checkBandChain20D cert20DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 2288186 4827168 4864444
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandCentralMidSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandOuterSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 2288186 4486828 4827168
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandCentralMidSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps) certSecondaryTroughBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 2288186 4410890 4486828
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandCentralMidSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 2288186 4090748 4410890
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandCentralMidSteps) certSecondaryTroughBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 2288186 3959174 4090748
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 2288186 3635944 3959174
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 2288186 3443186 3635944
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps ++ certSecondaryTroughBandLowerSteps) certSecondaryTroughBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 2288186 3169404 3443186
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandInitialMidSteps) certSecondaryTroughBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 2288186 2930644 3169404
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps ++ certSecondaryTroughBandInitialSteps) certSecondaryTroughBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 2288186 2694920 2930644
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandEntryMidSteps) certSecondaryTroughBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 2288186 2505244 2694920
    (certSecondaryTroughBandEntrySteps) certSecondaryTroughBandEntryMidSteps
    certSecondaryTroughBand_entry_valid certSecondaryTroughBand_entrymid_valid) certSecondaryTroughBand_initial_valid) certSecondaryTroughBand_initialmid_valid) certSecondaryTroughBand_lower_valid) certSecondaryTroughBand_lowermid_valid) certSecondaryTroughBand_central_valid) certSecondaryTroughBand_centralmid_valid) certSecondaryTroughBand_uppermid_valid) certSecondaryTroughBand_upper_valid) certSecondaryTroughBand_outer_valid) certSecondaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity20D
