module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificates (`NearOneCS` Bands 7..11)
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit

private theorem mk_sh {bp} {l r : CSTree} {ha hb hd ta tb td : Nat}
    (hl : checkCSTree bp l (ha * 2) (ha + hb) (hd * 2) ta tb td = true)
    (hr : checkCSTree bp r (ha + hb) (hb * 2) (hd * 2) ta tb td = true) :
    checkCSTree bp (.sh l r) ha hb hd ta tb td = true := by
  unfold checkCSTree; rw [hl, hr]; rfl

private theorem mk_st {bp} {l r : CSTree} {ha hb hd ta tb td : Nat}
    (hl : checkCSTree bp l ha hb hd (ta * 2) (ta + tb) (td * 2) = true)
    (hr : checkCSTree bp r ha hb hd (ta + tb) (tb * 2) (td * 2) = true) :
    checkCSTree bp (.st l r) ha hb hd ta tb td = true := by
  unfold checkCSTree; rw [hl, hr]; rfl


private theorem certCS_7_0 :
    checkCSTree (csBandPreA ivArith 7) (.st csSub_7_1 csSub_7_3) 0 1 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_7_1 :
    checkCSTree (csBandPreA ivArith 7) (.st csSub_7_4 (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 948251 926102) (.lf 944922 922943)) (.lf 938507 911543)) (.st (.lf 939582 918024) (.lf 930452 904111))) (.sh (.st (.lf 930035 897526) (.lf 921181 882489)) (.st (.lf 920910 889165) (.lf 910961 873190)))) (.st (.sh (.st (.lf 931727 911101) (.lf 921442 896242)) (.st (.lf 922823 903688) (.lf 911241 887886))) (.sh (.st (.lf 910695 880360) (.lf 899513 863446)) (.st (.lf 899126 871009) (.lf 886532 853109))))) (.sh (.st (.sh (.st (.lf 912026 866427) (.lf 902575 849330)) (.st (.lf 900664 856188) (.lf 890047 838152))) (.sh (.st (.lf 892840 831183) (.lf 882876 811970)) (.st (.lf 879148 819080) (.lf 867966 798943)))) (.st (.sh (.st (.lf 887925 845466) (.lf 876009 826512)) (.st (.lf 873511 834187) (.sh (.lf 864270 817391) (.lf 855775 811115)))) (.sh (.st (.lf 863776 806514) (.sh (.lf 855610 788885) (.lf 846713 782004))) (.st (.sh (.lf 850907 796688) (.lf 841587 789970)) (.sh (.lf 838507 777044) .pr)))))) (.st (.sh (.st (.sh (.st (.lf 912686 895745) (.lf 899593 878909)) (.st (.sh (.lf 904075 889338) (.lf 897764 884857)) (.sh (.lf 889699 871723) (.lf 882450 866714)))) (.sh (.st (.sh (.lf 889389 863596) (.lf 882316 858431)) (.sh (.lf 875614 844936) (.lf 867639 839267))) (.st (.sh (.lf 874692 853077) (.lf 866457 847538)) (.sh (.lf 859090 833419) (.st (.lf 854054 832500) (.lf 845612 822172)))))) (.st (.sh (.st (.sh (.lf 890936 880183) (.lf 883564 875310)) (.sh (.lf 874609 861481) (.lf 866124 856044))) (.st (.sh (.lf 875527 870189) (.lf 866772 864851)) (.sh (.lf 856874 850376) (.st (.lf 851870 849635) (.lf 841635 839171))))) (.sh (.st (.sh (.lf 857569 841772) (.st (.lf 852524 840941) (.lf 843240 830560))) (.sh (.st (.lf 844324 826344) (.sh (.lf 841569 821667) .pr)) (.st (.sh (.lf 840594 826217) .pr) .pr))) (.st (.sh (.st (.lf 842340 834850) (.sh (.lf 839132 830092) .pr)) (.st (.sh (.lf 837208 833365) .pr) .pr)) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 861349 825296) (.lf 852510 819139)) (.sh (.lf 846685 804678) (.st (.lf 842001 804967) (.sh (.lf 841870 803083) .pr)))) (.st (.sh (.st (.lf 847054 818040) (.lf 842228 811845)) (.st (.sh (.lf 842117 816372) .pr) .pr)) .pr)) (.sh (.st (.sh (.st (.lf 841305 797005) .pr) .pr) .pr) .pr)) .pr)))) 1 2 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_7_2 :
    checkCSTree (csBandPreA ivArith 7) (.st csSub_7_5 (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.lf 949159 805395) (.lf 947569 795537)) (.lf 934797 775363)) (.sh (.lf 945146 779955) (.lf 930744 752172))) (.st (.sh (.lf 923826 756245) (.lf 913978 739893)) (.sh (.lf 919144 731373) (.lf 908744 713765)))) (.sh (.st (.sh (.lf 941863 757635) (.lf 926580 726842)) (.sh (.lf 938501 733362) (.lf 922324 699148))) (.st (.sh (.lf 914334 704179) (.lf 903406 685198)) (.sh (.lf 909447 674386) (.lf 897951 653818))))) (.st (.sh (.st (.lf 900080 718093) (.lf 894135 690505)) (.lf 882869 695320)) (.sh (.lf 884980 644167) (.st (.lf 882869 695320) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 935058 706859) (.lf 917962 668748)) (.sh (.lf 931531 677863) (.lf 913493 635133))) (.st (.sh (.lf 904413 641507) (.lf 892359 619142)) (.sh (.lf 899260 605003) (.lf 886621 580447)))) (.sh (.st (.sh (.lf 927927 645970) (.lf 908901 597748)) (.sh (.lf 924234 610628) (.lf 904176 555675))) (.st (.lf 887176 549822) (.lf 881382 501292)))) (.st (.sh (.lf 875873 592579) .pr) (.sh (.lf 875873 592579) .pr)))) .pr)) 0 1 2 11 20 20 = true := by
  decide +kernel

private theorem certCS_7_3 :
    checkCSTree (csBandPreA ivArith 7) (.st (.sh (.st (.sh (.st (.sh (.st (.lf 872687 791680) (.lf 862313 770236)) (.st (.lf 856557 777732) (.lf 844942 755414))) (.sh (.st (.lf 852760 749804) .pr) (.st (.sh (.lf 842976 746140) .pr) .pr))) (.st (.sh (.st (.sh (.lf 843176 767009) (.lf 836346 764493)) (.sh (.lf 833606 749731) .pr)) .pr) .pr)) .pr) .pr) .pr) 1 2 2 11 20 20 = true := by
  decide +kernel

theorem certCSTree7 : checkCSTree (csBandPreA ivArith 7) nearOneCSTree7 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh certCS_7_0 certCS_7_1) (mk_sh certCS_7_2 certCS_7_3))

private theorem certCS_8_0 :
    checkCSTree (csBandPreA ivArith 8) csSub_8_2 0 1 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_8_1 :
    checkCSTree (csBandPreA ivArith 8) (.st csSub_8_3 (.sh (.st (.sh (.st (.sh (.st (.lf 946841 922976) (.lf 938812 909770)) (.st (.lf 939777 916546) (.lf 930726 902457))) (.sh (.st (.lf 930417 895555) (.lf 921678 880324)) (.st (.lf 921257 887353) (.lf 911414 871209)))) (.st (.sh (.st (.lf 931868 909716) (.lf 921674 894729)) (.st (.lf 922927 902425) (.lf 911414 886491))) (.sh (.st (.lf 911010 878689) (.lf 899912 861620)) (.st (.lf 899374 869520) (.lf 886887 851510))))) (.sh (.st (.sh (.st (.lf 912611 864058) (.lf 903272 846763)) (.st (.lf 901235 854038) (.lf 890718 835831))) (.sh (.st (.lf 893687 828446) (.lf 883846 809035)) (.st (.lf 879953 816607) (.lf 868918 796326)))) (.st (.sh (.st (.lf 888457 843545) (.lf 876654 824436)) (.st (.lf 873976 832508) (.sh (.lf 864880 815549) (.lf 856347 809425)))) (.sh (.st (.lf 864543 804326) (.sh (.lf 856547 786511) (.lf 847623 779819))) (.st (.sh (.lf 851657 794770) (.lf 842309 788209)) (.sh (.lf 839372 775046) .pr)))))) (.st (.sh (.st (.sh (.st (.lf 912686 894613) (.lf 899684 877692)) (.st (.lf 900894 886147) (.sh (.lf 889701 870655) (.lf 882415 865748)))) (.sh (.st (.lf 886089 859731) (.sh (.lf 875899 843525) (.lf 867902 837977))) (.st (.sh (.lf 874785 851970) (.lf 866503 846530)) (.sh (.lf 859288 832268) (.st (.lf 854165 831484) (.lf 845779 821154)))))) (.st (.sh (.st (.sh (.lf 890786 879361) (.lf 883332 874568)) (.sh (.lf 874519 860635) (.lf 865951 855319))) (.st (.sh (.lf 875217 869576) (.lf 866365 864344)) (.sh (.lf 856625 849766) (.st (.lf 851505 849142) (.lf 841310 838725))))) (.sh (.st (.sh (.lf 857541 840911) (.st (.lf 852406 840214) (.lf 843155 829851))) (.sh (.st (.lf 844372 825473) (.sh (.lf 841664 820758) .pr)) (.st (.sh (.lf 840571 825470) .pr) .pr))) (.st (.sh (.st (.lf 842130 834272) (.sh (.lf 838984 829492) .pr)) (.st (.sh (.lf 836931 832891) .pr) .pr)) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 861762 823813) (.lf 852858 817816)) (.sh (.lf 847217 803143) (.st (.lf 842446 803606) (.sh (.lf 842342 801693) .pr)))) (.st (.sh (.st (.lf 847328 816874) (.lf 842551 810654)) (.st (.sh (.lf 842332 815316) .pr) .pr)) .pr)) (.sh (.st (.sh (.st (.lf 841892 795474) .pr) .pr) .pr) .pr)) .pr)))) 1 2 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_8_2 :
    checkCSTree (csBandPreA ivArith 8) csSub_8_4 0 1 2 11 20 20 = true := by
  decide +kernel

private theorem certCS_8_3 :
    checkCSTree (csBandPreA ivArith 8) (.st (.sh (.st (.sh (.st (.sh (.st (.lf 873796 788531) (.lf 863560 766925)) (.st (.lf 857656 774980) (.lf 846180 752509))) (.sh (.st (.lf 854149 746330) .pr) (.st (.sh (.lf 844324 743031) .pr) .pr))) (.st (.sh (.st (.sh (.lf 844249 764532) (.lf 837377 762220)) (.sh (.lf 834812 747149) .pr)) .pr) .pr)) .pr) .pr) .pr) 1 2 2 11 20 20 = true := by
  decide +kernel

theorem certCSTree8 : checkCSTree (csBandPreA ivArith 8) nearOneCSTree8 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh certCS_8_0 certCS_8_1) (mk_sh certCS_8_2 certCS_8_3))

private theorem certCS_9_0 :
    checkCSTree (csBandPreA ivArith 9) csSub_9_2 0 1 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_9_1 :
    checkCSTree (csBandPreA ivArith 9) (.st csSub_9_3 csSub_9_4) 1 2 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_9_2 :
    checkCSTree (csBandPreA ivArith 9) (.st csSub_9_5 (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.lf 947387 805352) (.lf 945761 796692)) (.lf 931523 775434)) (.sh (.lf 943290 783194) (.lf 927274 754977))) (.st (.sh (.lf 919251 755744) (.lf 908212 738789)) (.sh (.lf 914315 733629) (.lf 902661 715394)))) (.sh (.st (.sh (.lf 939952 764229) (.lf 922968 733159)) (.sh (.lf 936539 744046) (.lf 918556 709843))) (.st (.sh (.lf 909277 709974) (.lf 896985 690298)) (.sh (.lf 904119 684565) (.lf 891199 663351))))) (.st (.sh (.st (.lf 892612 716029) (.lf 886217 691053)) (.st (.lf 873220 691522) (.lf 873220 691522))) (.sh (.st (.lf 879702 664285) (.lf 873064 635452)) (.st (.sh (.lf 872657 677929) .pr) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 933073 722644) (.lf 914064 684863)) (.sh (.lf 929564 699893) (.lf 909513 658099))) (.st (.sh (.lf 898888 657300) (.lf 885309 634277)) (.sh (.lf 893528 627860) (.lf 879280 602811)))) (.sh (.st (.sh (.lf 925983 675645) (.lf 904839 629339)) (.sh (.lf 922341 649831) (.lf 900108 598333))) (.st (.sh (.lf 888066 596030) (.lf 873133 568590)) (.sh (.lf 882502 561442) (.lf 866847 531077))))) (.st (.sh (.st (.lf 866665 606083) (.sh (.lf 865896 580696) .pr)) .pr) (.sh (.st (.sh (.lf 862347 562090) .pr) (.sh (.lf 862347 562090) .pr)) .pr)))) .pr)) 0 1 2 11 20 20 = true := by
  decide +kernel

private theorem certCS_9_3 :
    checkCSTree (csBandPreA ivArith 9) (.st (.sh (.st (.sh (.st (.sh (.st (.lf 864665 778331) (.lf 853495 756286)) (.st (.sh (.lf 851607 767299) (.lf 842282 759781)) (.sh (.lf 839398 744488) (.lf 829353 736481)))) (.sh (.st (.lf 843180 735366) .pr) (.st (.sh (.lf 832407 731114) .pr) .pr))) (.st (.sh (.st (.sh (.lf 832366 752106) (.st (.lf 825440 750176) (.sh (.lf 824212 745697) .pr))) (.sh (.st (.lf 822134 734375) (.sh (.lf 821204 730043) .pr)) .pr)) .pr) .pr)) .pr) .pr) .pr) 1 2 2 11 20 20 = true := by
  decide +kernel

theorem certCSTree9 : checkCSTree (csBandPreA ivArith 9) nearOneCSTree9 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh certCS_9_0 certCS_9_1) (mk_sh certCS_9_2 certCS_9_3))

private theorem certCS_10_0 :
    checkCSTree (csBandPreA ivArith 10) (.st csSub_10_0 (.sh csSub_10_1 (.st (.sh (.st (.sh (.st (.sh (.lf 970379 941779) (.lf 967834 938981)) (.sh (.lf 965740 931484) (.lf 962800 928271))) (.st (.sh (.lf 965206 936187) (.lf 962480 933329)) (.sh (.lf 959784 925034) (.lf 956643 921752)))) (.sh (.st (.sh (.lf 960835 920327) (.lf 957502 916657)) (.sh (.lf 955680 908293) (.lf 951930 904151))) (.st (.sh (.lf 954074 912978) (.lf 950508 909263)) (.lf 946082 897901)))) (.st (.sh (.st (.sh (.lf 959630 930469) (.lf 956656 927518)) (.lf 951680 916767)) (.st (.lf 951944 923029) (.lf 944550 909915))) (.sh (.st (.lf 944875 903596) (.lf 937742 889457)) (.st (.lf 936770 895840) (.lf 928615 880757))))) (.sh (.st (.sh (.st (.lf 948243 893050) (.lf 942423 878937)) (.st (.lf 939595 883766) (.lf 932860 868666))) (.sh (.st (.lf 936383 863884) (.lf 930169 847898)) (.st (.lf 925901 852607) (.lf 918711 835577)))) (.st (.sh (.st (.lf 930306 874346) (.lf 922579 858286)) (.st (.lf 920164 864694) (.lf 911368 847642))) (.sh (.lf 910553 832330) (.lf 897702 820208))))))) 0 1 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_10_1 :
    checkCSTree (csBandPreA ivArith 10) (.st csSub_10_2 (.sh (.st (.sh (.st (.sh (.st (.lf 945092 916763) (.lf 936653 902747)) (.st (.lf 937441 910134) (.lf 927876 895196))) (.sh (.st (.lf 927824 887752) (.lf 918559 871708)) (.st (.lf 917849 879233) (.lf 907377 862224)))) (.st (.sh (.st (.lf 928848 903078) (.lf 918024 887169)) (.st (.lf 919120 895507) (.lf 906854 878601))) (.sh (.st (.lf 906660 870220) (.lf 894837 852217)) (.st (.lf 893998 860623) (.lf 880615 841589))))) (.sh (.st (.sh (.st (.lf 908961 854668) (.lf 899026 836660)) (.st (.lf 896519 844213) (.lf 885268 825184))) (.sh (.lf 883534 807715) (.st (.lf 873698 805170) (.lf 861813 784132)))) (.st (.sh (.st (.lf 882544 833205) (.lf 869871 813186)) (.st (.lf 866726 821557) (.lf 852394 800506))) (.sh (.st (.lf 856801 792156) (.lf 843403 770145)) (.st (.sh (.lf 842670 781964) (.lf 832427 774913)) (.sh (.lf 829370 761346) .pr)))))) (.st (.sh (.st (.sh (.st (.lf 907995 887369) (.lf 894068 869397)) (.st (.lf 895145 878519) (.lf 879341 859448))) (.sh (.st (.lf 879516 850336) (.lf 864333 830244)) (.st (.sh (.lf 867216 842111) (.lf 858226 836385)) (.sh (.lf 850525 821197) (.lf 840425 814893))))) (.st (.sh (.st (.lf 880222 868900) (.sh (.lf 866746 851427) (.lf 857465 845786))) (.st (.sh (.lf 867323 861081) (.lf 857771 855536)) (.sh (.lf 847378 839888) (.lf 836396 833719)))) (.sh (.st (.sh (.lf 848501 830388) (.lf 837976 824152)) (.sh (.st (.lf 834337 813944) (.lf 831145 810241)) (.st (.lf 829794 815036) .pr))) (.st (.sh (.st (.lf 831813 823306) (.lf 827927 819162)) (.st (.lf 825572 822650) .pr)) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 853399 812324) (.lf 843691 805912)) (.sh (.lf 837661 790496) (.st (.lf 832426 790882) (.lf 832426 790882)))) (.st (.sh (.lf 833258 799276) (.st (.lf 832034 804688) .pr)) .pr)) (.sh (.st (.sh (.st (.lf 831891 782394) .pr) .pr) .pr) .pr)) .pr)))) 1 2 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_10_2 :
    checkCSTree (csBandPreA ivArith 10) csSub_10_4 0 1 2 11 20 20 = true := by
  decide +kernel

private theorem certCS_10_3 :
    checkCSTree (csBandPreA ivArith 10) (.st (.sh (.st (.sh (.st (.sh (.lf 861950 765610) (.st (.lf 849648 762093) (.lf 837223 739015))) (.sh (.st (.lf 846201 733494) .pr) (.st (.sh (.lf 835280 729527) .pr) .pr))) (.st (.sh (.st (.sh (.lf 834911 750912) (.lf 827294 748242)) (.sh (.lf 824637 732971) .pr)) .pr) .pr)) .pr) .pr) .pr) 1 2 2 11 20 20 = true := by
  decide +kernel

theorem certCSTree10 : checkCSTree (csBandPreA ivArith 10) nearOneCSTree10 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh certCS_10_0 certCS_10_1) (mk_sh certCS_10_2 certCS_10_3))

private theorem certCS_11_0 :
    checkCSTree (csBandPreA ivArith 11) (.st csSub_11_0 (.sh csSub_11_1 (.st (.sh (.st (.sh (.st (.sh (.lf 971143 939164) (.lf 968586 936405)) (.sh (.lf 966603 928506) (.lf 963664 925321))) (.st (.sh (.lf 965939 933620) (.lf 963181 930814)) (.sh (.lf 960606 922122) (.lf 957449 918909)))) (.sh (.st (.sh (.lf 961811 916967) (.lf 958452 913335)) (.lf 954901 902486)) (.st (.lf 953203 907875) (.lf 947101 894286)))) (.st (.sh (.st (.lf 958842 926546) (.lf 952451 913967)) (.st (.lf 952552 920632) (.lf 945213 907206))) (.sh (.st (.lf 945721 900455) (.lf 938663 885955)) (.st (.lf 937503 892784) (.lf 929428 877376))))) (.sh (.st (.sh (.st (.lf 949420 888928) (.lf 943720 874442)) (.st (.lf 940701 879782) (.lf 934078 864331))) (.sh (.st (.lf 937801 859030) (.lf 931664 842650)) (.lf 923669 839335))) (.st (.sh (.lf 927530 862404) (.lf 916695 852410)) (.sh (.lf 911747 827617) (.lf 898696 815668))))))) 0 1 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_11_1 :
    checkCSTree (csBandPreA ivArith 11) (.st csSub_11_2 (.sh (.st (.sh (.st (.sh (.st (.lf 945592 914443) (.lf 937227 900130)) (.st (.lf 937825 907906) (.lf 928292 892657))) (.sh (.st (.lf 928406 884790) (.lf 919209 868447)) (.st (.lf 918271 876379) (.lf 907831 859080)))) (.st (.sh (.st (.lf 929070 900924) (.lf 918243 884737)) (.st (.lf 919154 893459) (.lf 906856 876279))) (.sh (.st (.lf 906884 867492) (.lf 895036 849206)) (.st (.lf 893970 858010) (.lf 880539 838715))))) (.sh (.st (.sh (.lf 904736 842028) (.st (.lf 896983 840751) (.lf 885757 821424))) (.sh (.lf 884286 803347) (.st (.lf 874170 801107) (.lf 862275 779799)))) (.st (.sh (.st (.lf 882739 829884) (.lf 870020 809563)) (.st (.lf 866588 818361) (.lf 852204 797042))) (.sh (.st (.lf 856940 788256) (.lf 843476 765936)) (.st (.sh (.lf 842503 778162) (.lf 832059 771222)) (.sh (.lf 829138 757290) .pr)))))) (.st (.sh (.st (.sh (.st (.lf 907783 885419) (.lf 893827 867205)) (.st (.lf 894681 876708) (.lf 878758 857382))) (.sh (.st (.lf 879180 847867) (.lf 863920 827507)) (.st (.sh (.lf 866610 839751) (.lf 857425 834076)) (.sh (.lf 849821 818560) (.lf 839475 812312))))) (.st (.sh (.st (.lf 879396 867202) (.sh (.lf 865872 849459) (.lf 856384 843887))) (.st (.sh (.lf 866202 859504) (.lf 856411 854018)) (.sh (.lf 846066 838073) (.lf 834821 831967)))) (.sh (.st (.sh (.lf 847474 828157) (.lf 836694 822000)) (.sh (.st (.lf 833170 811519) (.lf 829965 807759)) (.st (.lf 828438 812779) .pr))) (.st (.sh (.st (.lf 830338 821298) (.sh (.lf 826969 816083) .pr)) (.st (.lf 823882 820785) .pr)) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 852973 809252) (.lf 843076 802925)) (.sh (.lf 837151 787150) (.st (.lf 831705 787712) (.lf 831705 787712)))) (.st (.sh (.lf 832394 796352) (.st (.lf 831020 801990) .pr)) .pr)) (.sh (.st (.sh (.st (.lf 831354 778958) .pr) .pr) .pr) .pr)) .pr)))) 1 2 2 2 11 20 = true := by
  decide +kernel

private theorem certCS_11_2 :
    checkCSTree (csBandPreA ivArith 11) csSub_11_4 0 1 2 11 20 20 = true := by
  decide +kernel

private theorem certCS_11_3 :
    checkCSTree (csBandPreA ivArith 11) (.st (.sh (.st (.sh (.st (.sh (.lf 862728 760653) (.st (.lf 850090 757457) (.lf 837621 734128))) (.sh (.st (.lf 846987 728184) .pr) (.st (.sh (.lf 835767 724430) .pr) .pr))) (.st (.sh (.st (.sh (.lf 835046 746399) (.lf 827209 743867)) (.sh (.lf 824728 728277) .pr)) .pr) .pr)) .pr) .pr) .pr) 1 2 2 11 20 20 = true := by
  decide +kernel

theorem certCSTree11 : checkCSTree (csBandPreA ivArith 11) nearOneCSTree11 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh certCS_11_0 certCS_11_1) (mk_sh certCS_11_2 certCS_11_3))

end TruthMines.TsallisMutualInformation
end
