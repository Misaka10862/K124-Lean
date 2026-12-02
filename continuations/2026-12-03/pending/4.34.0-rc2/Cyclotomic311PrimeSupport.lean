import Cyclotomic311Norms
namespace K124.Period311
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
private def selectPrime (l : ℕ) : Bool := decide (l.Prime ∧ (l=311 ∨ l^62%311=1))

private theorem slice0to32 : (List.range' 0 32).filter selectPrime = [7,11,13] := by decide +kernel

private theorem slice32to64 : (List.range' 32 32).filter selectPrime = [41,47,61] := by decide +kernel

private theorem slice64to96 : (List.range' 64 32).filter selectPrime = [83,89] := by decide +kernel

private theorem slice96to128 : (List.range' 96 32).filter selectPrime = [113] := by decide +kernel

private theorem slice128to160 : (List.range' 128 32).filter selectPrime = [] := by decide +kernel

private theorem slice160to192 : (List.range' 160 32).filter selectPrime = [] := by decide +kernel

private theorem slice192to224 : (List.range' 192 32).filter selectPrime = [] := by decide +kernel

private theorem slice224to256 : (List.range' 224 32).filter selectPrime = [] := by decide +kernel

private theorem slice256to288 : (List.range' 256 32).filter selectPrime = [] := by decide +kernel

private theorem slice288to320 : (List.range' 288 32).filter selectPrime = [293,311] := by decide +kernel

private theorem slice320to352 : (List.range' 320 32).filter selectPrime = [331] := by decide +kernel

private theorem slice352to384 : (List.range' 352 32).filter selectPrime = [379] := by decide +kernel

private theorem slice384to416 : (List.range' 384 32).filter selectPrime = [397] := by decide +kernel

private theorem slice416to448 : (List.range' 416 32).filter selectPrime = [] := by decide +kernel

private theorem slice448to480 : (List.range' 448 32).filter selectPrime = [457,479] := by decide +kernel

private theorem slice480to512 : (List.range' 480 32).filter selectPrime = [509] := by decide +kernel

private theorem slice512to544 : (List.range' 512 32).filter selectPrime = [] := by decide +kernel

private theorem slice544to576 : (List.range' 544 32).filter selectPrime = [571] := by decide +kernel

private theorem slice576to608 : (List.range' 576 32).filter selectPrime = [607] := by decide +kernel

private theorem slice608to640 : (List.range' 608 32).filter selectPrime = [] := by decide +kernel

private theorem slice640to672 : (List.range' 640 32).filter selectPrime = [] := by decide +kernel

private theorem slice672to704 : (List.range' 672 32).filter selectPrime = [673,683] := by decide +kernel

private theorem slice704to736 : (List.range' 704 32).filter selectPrime = [709,727] := by decide +kernel

private theorem slice736to768 : (List.range' 736 32).filter selectPrime = [743] := by decide +kernel

private theorem slice768to800 : (List.range' 768 32).filter selectPrime = [787] := by decide +kernel

private theorem slice800to832 : (List.range' 800 32).filter selectPrime = [] := by decide +kernel

private theorem slice832to864 : (List.range' 832 32).filter selectPrime = [] := by decide +kernel

private theorem slice864to896 : (List.range' 864 32).filter selectPrime = [887] := by decide +kernel

private theorem slice896to928 : (List.range' 896 32).filter selectPrime = [] := by decide +kernel

private theorem slice928to960 : (List.range' 928 32).filter selectPrime = [953] := by decide +kernel

private theorem slice960to992 : (List.range' 960 32).filter selectPrime = [] := by decide +kernel

private theorem slice992to1024 : (List.range' 992 32).filter selectPrime = [1019] := by decide +kernel

private theorem slice1024to1056 : (List.range' 1024 32).filter selectPrime = [1049] := by decide +kernel

private theorem slice1056to1088 : (List.range' 1056 32).filter selectPrime = [] := by decide +kernel

private theorem slice1088to1120 : (List.range' 1088 32).filter selectPrime = [] := by decide +kernel

private theorem slice1120to1152 : (List.range' 1120 32).filter selectPrime = [1123] := by decide +kernel

private theorem slice1152to1184 : (List.range' 1152 32).filter selectPrime = [1153] := by decide +kernel

private theorem slice1184to1216 : (List.range' 1184 32).filter selectPrime = [1193] := by decide +kernel

private theorem slice1216to1248 : (List.range' 1216 32).filter selectPrime = [1229,1231,1237] := by decide +kernel

private theorem slice1248to1280 : (List.range' 1248 32).filter selectPrime = [1259] := by decide +kernel

private theorem slice1280to1312 : (List.range' 1280 32).filter selectPrime = [1291] := by decide +kernel

private theorem slice1312to1344 : (List.range' 1312 32).filter selectPrime = [1321,1327] := by decide +kernel

private theorem slice1344to1376 : (List.range' 1344 32).filter selectPrime = [] := by decide +kernel

private theorem slice1376to1408 : (List.range' 1376 32).filter selectPrime = [] := by decide +kernel

private theorem slice1408to1440 : (List.range' 1408 32).filter selectPrime = [1409,1429,1439] := by decide +kernel

private theorem slice1440to1472 : (List.range' 1440 32).filter selectPrime = [] := by decide +kernel

private theorem slice1472to1504 : (List.range' 1472 32).filter selectPrime = [1487] := by decide +kernel

private theorem slice1504to1536 : (List.range' 1504 32).filter selectPrime = [1523,1531] := by decide +kernel

private theorem slice1536to1568 : (List.range' 1536 32).filter selectPrime = [] := by decide +kernel

private theorem slice1568to1600 : (List.range' 1568 32).filter selectPrime = [1579] := by decide +kernel

private theorem slice1600to1632 : (List.range' 1600 32).filter selectPrime = [1601] := by decide +kernel

private theorem slice1632to1664 : (List.range' 1632 32).filter selectPrime = [] := by decide +kernel

private theorem slice1664to1696 : (List.range' 1664 32).filter selectPrime = [] := by decide +kernel

private theorem slice1696to1728 : (List.range' 1696 32).filter selectPrime = [1697,1723] := by decide +kernel

private theorem slice1728to1760 : (List.range' 1728 32).filter selectPrime = [1753] := by decide +kernel

private theorem slice1760to1792 : (List.range' 1760 32).filter selectPrime = [1777,1783,1789] := by decide +kernel

private theorem slice1792to1824 : (List.range' 1792 32).filter selectPrime = [] := by decide +kernel

private theorem slice1824to1856 : (List.range' 1824 32).filter selectPrime = [] := by decide +kernel

private theorem slice1856to1888 : (List.range' 1856 32).filter selectPrime = [1867,1873,1877,1879] := by decide +kernel

private theorem slice1888to1920 : (List.range' 1888 32).filter selectPrime = [1907,1913] := by decide +kernel

private theorem slice1920to1952 : (List.range' 1920 32).filter selectPrime = [1949] := by decide +kernel

private theorem slice1952to1984 : (List.range' 1952 32).filter selectPrime = [1979] := by decide +kernel

private theorem slice1984to2016 : (List.range' 1984 32).filter selectPrime = [1987] := by decide +kernel

private theorem slice2016to2048 : (List.range' 2016 32).filter selectPrime = [] := by decide +kernel

private theorem slice2048to2080 : (List.range' 2048 32).filter selectPrime = [] := by decide +kernel

private theorem slice2080to2112 : (List.range' 2080 32).filter selectPrime = [] := by decide +kernel

private theorem slice2112to2144 : (List.range' 2112 32).filter selectPrime = [2131] := by decide +kernel

private theorem slice2144to2176 : (List.range' 2144 32).filter selectPrime = [2153] := by decide +kernel

private theorem slice2176to2208 : (List.range' 2176 32).filter selectPrime = [] := by decide +kernel

private theorem slice2208to2240 : (List.range' 2208 32).filter selectPrime = [] := by decide +kernel

private theorem slice2240to2272 : (List.range' 2240 32).filter selectPrime = [] := by decide +kernel

private theorem slice2272to2304 : (List.range' 2272 32).filter selectPrime = [2293] := by decide +kernel

private theorem slice2304to2336 : (List.range' 2304 32).filter selectPrime = [] := by decide +kernel

private theorem slice2336to2368 : (List.range' 2336 32).filter selectPrime = [] := by decide +kernel

private theorem slice2368to2400 : (List.range' 2368 32).filter selectPrime = [2383,2399] := by decide +kernel

private theorem slice2400to2432 : (List.range' 2400 32).filter selectPrime = [2411] := by decide +kernel

private theorem slice2432to2464 : (List.range' 2432 32).filter selectPrime = [2437,2441,2447] := by decide +kernel

private theorem slice2464to2496 : (List.range' 2464 32).filter selectPrime = [2473,2477] := by decide +kernel

private theorem slice2496to2528 : (List.range' 2496 32).filter selectPrime = [2503] := by decide +kernel

private theorem slice2528to2560 : (List.range' 2528 32).filter selectPrime = [2539,2549] := by decide +kernel

private theorem slice2560to2592 : (List.range' 2560 32).filter selectPrime = [2579] := by decide +kernel

private theorem slice2592to2624 : (List.range' 2592 32).filter selectPrime = [2593,2609] := by decide +kernel

private theorem slice2624to2656 : (List.range' 2624 32).filter selectPrime = [] := by decide +kernel

private theorem slice2656to2688 : (List.range' 2656 32).filter selectPrime = [2657,2659,2683] := by decide +kernel

private theorem slice2688to2720 : (List.range' 2688 32).filter selectPrime = [2713] := by decide +kernel

private theorem slice2720to2752 : (List.range' 2720 32).filter selectPrime = [2731] := by decide +kernel

private theorem slice2752to2784 : (List.range' 2752 32).filter selectPrime = [2753,2767] := by decide +kernel

private theorem slice2784to2816 : (List.range' 2784 32).filter selectPrime = [] := by decide +kernel

private theorem slice2816to2848 : (List.range' 2816 32).filter selectPrime = [2819] := by decide +kernel

private theorem slice2848to2880 : (List.range' 2848 32).filter selectPrime = [] := by decide +kernel

private theorem slice2880to2912 : (List.range' 2880 32).filter selectPrime = [] := by decide +kernel

private theorem slice2912to2944 : (List.range' 2912 32).filter selectPrime = [2939] := by decide +kernel

private theorem slice2944to2976 : (List.range' 2944 32).filter selectPrime = [] := by decide +kernel

private theorem slice2976to3008 : (List.range' 2976 32).filter selectPrime = [] := by decide +kernel

private theorem slice3008to3040 : (List.range' 3008 32).filter selectPrime = [3019,3023] := by decide +kernel

private theorem slice3040to3072 : (List.range' 3040 32).filter selectPrime = [3049,3061] := by decide +kernel

private theorem slice3072to3104 : (List.range' 3072 32).filter selectPrime = [] := by decide +kernel

private theorem slice3104to3136 : (List.range' 3104 32).filter selectPrime = [3109,3121] := by decide +kernel

private theorem slice3136to3168 : (List.range' 3136 32).filter selectPrime = [] := by decide +kernel

private theorem slice3168to3200 : (List.range' 3168 32).filter selectPrime = [3187] := by decide +kernel

private theorem slice3200to3232 : (List.range' 3200 32).filter selectPrime = [] := by decide +kernel

private theorem slice3232to3264 : (List.range' 3232 32).filter selectPrime = [3253] := by decide +kernel

private theorem slice3264to3296 : (List.range' 3264 32).filter selectPrime = [] := by decide +kernel

private theorem slice3296to3328 : (List.range' 3296 32).filter selectPrime = [] := by decide +kernel

private theorem slice3328to3360 : (List.range' 3328 32).filter selectPrime = [] := by decide +kernel

private theorem slice3360to3392 : (List.range' 3360 32).filter selectPrime = [3389] := by decide +kernel

private theorem slice3392to3424 : (List.range' 3392 32).filter selectPrime = [] := by decide +kernel

private theorem slice3424to3456 : (List.range' 3424 32).filter selectPrime = [] := by decide +kernel

private theorem slice3456to3488 : (List.range' 3456 32).filter selectPrime = [3467] := by decide +kernel

private theorem slice3488to3520 : (List.range' 3488 32).filter selectPrime = [] := by decide +kernel

private theorem slice3520to3552 : (List.range' 3520 32).filter selectPrime = [3547] := by decide +kernel

private theorem slice3552to3584 : (List.range' 3552 32).filter selectPrime = [] := by decide +kernel

private theorem slice3584to3616 : (List.range' 3584 32).filter selectPrime = [] := by decide +kernel

private theorem slice3616to3648 : (List.range' 3616 32).filter selectPrime = [3643] := by decide +kernel

private theorem slice3648to3680 : (List.range' 3648 32).filter selectPrime = [3671] := by decide +kernel

private theorem slice3680to3712 : (List.range' 3680 32).filter selectPrime = [3691] := by decide +kernel

private theorem slice3712to3715 : (List.range' 3712 3).filter selectPrime = [] := by decide +kernel

private theorem slice0to64 : (List.range' 0 64).filter selectPrime = [7,11,13,41,47,61] := by
  have ht : List.range' 0 64 = List.range' 0 32 ++ List.range' 32 32 :=
    (List.range'_append_1 (s:=0) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice0to32,slice32to64]
  all_goals rfl

private theorem slice64to128 : (List.range' 64 64).filter selectPrime = [83,89,113] := by
  have ht : List.range' 64 64 = List.range' 64 32 ++ List.range' 96 32 :=
    (List.range'_append_1 (s:=64) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice64to96,slice96to128]
  all_goals rfl

private theorem slice128to192 : (List.range' 128 64).filter selectPrime = [] := by
  have ht : List.range' 128 64 = List.range' 128 32 ++ List.range' 160 32 :=
    (List.range'_append_1 (s:=128) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice128to160,slice160to192]
  all_goals rfl

private theorem slice192to256 : (List.range' 192 64).filter selectPrime = [] := by
  have ht : List.range' 192 64 = List.range' 192 32 ++ List.range' 224 32 :=
    (List.range'_append_1 (s:=192) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice192to224,slice224to256]
  all_goals rfl

private theorem slice256to320 : (List.range' 256 64).filter selectPrime = [293,311] := by
  have ht : List.range' 256 64 = List.range' 256 32 ++ List.range' 288 32 :=
    (List.range'_append_1 (s:=256) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice256to288,slice288to320]
  all_goals rfl

private theorem slice320to384 : (List.range' 320 64).filter selectPrime = [331,379] := by
  have ht : List.range' 320 64 = List.range' 320 32 ++ List.range' 352 32 :=
    (List.range'_append_1 (s:=320) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice320to352,slice352to384]
  all_goals rfl

private theorem slice384to448 : (List.range' 384 64).filter selectPrime = [397] := by
  have ht : List.range' 384 64 = List.range' 384 32 ++ List.range' 416 32 :=
    (List.range'_append_1 (s:=384) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice384to416,slice416to448]
  all_goals rfl

private theorem slice448to512 : (List.range' 448 64).filter selectPrime = [457,479,509] := by
  have ht : List.range' 448 64 = List.range' 448 32 ++ List.range' 480 32 :=
    (List.range'_append_1 (s:=448) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice448to480,slice480to512]
  all_goals rfl

private theorem slice512to576 : (List.range' 512 64).filter selectPrime = [571] := by
  have ht : List.range' 512 64 = List.range' 512 32 ++ List.range' 544 32 :=
    (List.range'_append_1 (s:=512) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice512to544,slice544to576]
  all_goals rfl

private theorem slice576to640 : (List.range' 576 64).filter selectPrime = [607] := by
  have ht : List.range' 576 64 = List.range' 576 32 ++ List.range' 608 32 :=
    (List.range'_append_1 (s:=576) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice576to608,slice608to640]
  all_goals rfl

private theorem slice640to704 : (List.range' 640 64).filter selectPrime = [673,683] := by
  have ht : List.range' 640 64 = List.range' 640 32 ++ List.range' 672 32 :=
    (List.range'_append_1 (s:=640) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice640to672,slice672to704]
  all_goals rfl

private theorem slice704to768 : (List.range' 704 64).filter selectPrime = [709,727,743] := by
  have ht : List.range' 704 64 = List.range' 704 32 ++ List.range' 736 32 :=
    (List.range'_append_1 (s:=704) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice704to736,slice736to768]
  all_goals rfl

private theorem slice768to832 : (List.range' 768 64).filter selectPrime = [787] := by
  have ht : List.range' 768 64 = List.range' 768 32 ++ List.range' 800 32 :=
    (List.range'_append_1 (s:=768) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice768to800,slice800to832]
  all_goals rfl

private theorem slice832to896 : (List.range' 832 64).filter selectPrime = [887] := by
  have ht : List.range' 832 64 = List.range' 832 32 ++ List.range' 864 32 :=
    (List.range'_append_1 (s:=832) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice832to864,slice864to896]
  all_goals rfl

private theorem slice896to960 : (List.range' 896 64).filter selectPrime = [953] := by
  have ht : List.range' 896 64 = List.range' 896 32 ++ List.range' 928 32 :=
    (List.range'_append_1 (s:=896) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice896to928,slice928to960]
  all_goals rfl

private theorem slice960to1024 : (List.range' 960 64).filter selectPrime = [1019] := by
  have ht : List.range' 960 64 = List.range' 960 32 ++ List.range' 992 32 :=
    (List.range'_append_1 (s:=960) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice960to992,slice992to1024]
  all_goals rfl

private theorem slice1024to1088 : (List.range' 1024 64).filter selectPrime = [1049] := by
  have ht : List.range' 1024 64 = List.range' 1024 32 ++ List.range' 1056 32 :=
    (List.range'_append_1 (s:=1024) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1024to1056,slice1056to1088]
  all_goals rfl

private theorem slice1088to1152 : (List.range' 1088 64).filter selectPrime = [1123] := by
  have ht : List.range' 1088 64 = List.range' 1088 32 ++ List.range' 1120 32 :=
    (List.range'_append_1 (s:=1088) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1088to1120,slice1120to1152]
  all_goals rfl

private theorem slice1152to1216 : (List.range' 1152 64).filter selectPrime = [1153,1193] := by
  have ht : List.range' 1152 64 = List.range' 1152 32 ++ List.range' 1184 32 :=
    (List.range'_append_1 (s:=1152) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1152to1184,slice1184to1216]
  all_goals rfl

private theorem slice1216to1280 : (List.range' 1216 64).filter selectPrime = [1229,1231,1237,1259] := by
  have ht : List.range' 1216 64 = List.range' 1216 32 ++ List.range' 1248 32 :=
    (List.range'_append_1 (s:=1216) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1216to1248,slice1248to1280]
  all_goals rfl

private theorem slice1280to1344 : (List.range' 1280 64).filter selectPrime = [1291,1321,1327] := by
  have ht : List.range' 1280 64 = List.range' 1280 32 ++ List.range' 1312 32 :=
    (List.range'_append_1 (s:=1280) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1280to1312,slice1312to1344]
  all_goals rfl

private theorem slice1344to1408 : (List.range' 1344 64).filter selectPrime = [] := by
  have ht : List.range' 1344 64 = List.range' 1344 32 ++ List.range' 1376 32 :=
    (List.range'_append_1 (s:=1344) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1344to1376,slice1376to1408]
  all_goals rfl

private theorem slice1408to1472 : (List.range' 1408 64).filter selectPrime = [1409,1429,1439] := by
  have ht : List.range' 1408 64 = List.range' 1408 32 ++ List.range' 1440 32 :=
    (List.range'_append_1 (s:=1408) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1408to1440,slice1440to1472]
  all_goals rfl

private theorem slice1472to1536 : (List.range' 1472 64).filter selectPrime = [1487,1523,1531] := by
  have ht : List.range' 1472 64 = List.range' 1472 32 ++ List.range' 1504 32 :=
    (List.range'_append_1 (s:=1472) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1472to1504,slice1504to1536]
  all_goals rfl

private theorem slice1536to1600 : (List.range' 1536 64).filter selectPrime = [1579] := by
  have ht : List.range' 1536 64 = List.range' 1536 32 ++ List.range' 1568 32 :=
    (List.range'_append_1 (s:=1536) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1536to1568,slice1568to1600]
  all_goals rfl

private theorem slice1600to1664 : (List.range' 1600 64).filter selectPrime = [1601] := by
  have ht : List.range' 1600 64 = List.range' 1600 32 ++ List.range' 1632 32 :=
    (List.range'_append_1 (s:=1600) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1600to1632,slice1632to1664]
  all_goals rfl

private theorem slice1664to1728 : (List.range' 1664 64).filter selectPrime = [1697,1723] := by
  have ht : List.range' 1664 64 = List.range' 1664 32 ++ List.range' 1696 32 :=
    (List.range'_append_1 (s:=1664) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1664to1696,slice1696to1728]
  all_goals rfl

private theorem slice1728to1792 : (List.range' 1728 64).filter selectPrime = [1753,1777,1783,1789] := by
  have ht : List.range' 1728 64 = List.range' 1728 32 ++ List.range' 1760 32 :=
    (List.range'_append_1 (s:=1728) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1728to1760,slice1760to1792]
  all_goals rfl

private theorem slice1792to1856 : (List.range' 1792 64).filter selectPrime = [] := by
  have ht : List.range' 1792 64 = List.range' 1792 32 ++ List.range' 1824 32 :=
    (List.range'_append_1 (s:=1792) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1792to1824,slice1824to1856]
  all_goals rfl

private theorem slice1856to1920 : (List.range' 1856 64).filter selectPrime = [1867,1873,1877,1879,1907,1913] := by
  have ht : List.range' 1856 64 = List.range' 1856 32 ++ List.range' 1888 32 :=
    (List.range'_append_1 (s:=1856) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1856to1888,slice1888to1920]
  all_goals rfl

private theorem slice1920to1984 : (List.range' 1920 64).filter selectPrime = [1949,1979] := by
  have ht : List.range' 1920 64 = List.range' 1920 32 ++ List.range' 1952 32 :=
    (List.range'_append_1 (s:=1920) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1920to1952,slice1952to1984]
  all_goals rfl

private theorem slice1984to2048 : (List.range' 1984 64).filter selectPrime = [1987] := by
  have ht : List.range' 1984 64 = List.range' 1984 32 ++ List.range' 2016 32 :=
    (List.range'_append_1 (s:=1984) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice1984to2016,slice2016to2048]
  all_goals rfl

private theorem slice2048to2112 : (List.range' 2048 64).filter selectPrime = [] := by
  have ht : List.range' 2048 64 = List.range' 2048 32 ++ List.range' 2080 32 :=
    (List.range'_append_1 (s:=2048) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2048to2080,slice2080to2112]
  all_goals rfl

private theorem slice2112to2176 : (List.range' 2112 64).filter selectPrime = [2131,2153] := by
  have ht : List.range' 2112 64 = List.range' 2112 32 ++ List.range' 2144 32 :=
    (List.range'_append_1 (s:=2112) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2112to2144,slice2144to2176]
  all_goals rfl

private theorem slice2176to2240 : (List.range' 2176 64).filter selectPrime = [] := by
  have ht : List.range' 2176 64 = List.range' 2176 32 ++ List.range' 2208 32 :=
    (List.range'_append_1 (s:=2176) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2176to2208,slice2208to2240]
  all_goals rfl

private theorem slice2240to2304 : (List.range' 2240 64).filter selectPrime = [2293] := by
  have ht : List.range' 2240 64 = List.range' 2240 32 ++ List.range' 2272 32 :=
    (List.range'_append_1 (s:=2240) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2240to2272,slice2272to2304]
  all_goals rfl

private theorem slice2304to2368 : (List.range' 2304 64).filter selectPrime = [] := by
  have ht : List.range' 2304 64 = List.range' 2304 32 ++ List.range' 2336 32 :=
    (List.range'_append_1 (s:=2304) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2304to2336,slice2336to2368]
  all_goals rfl

private theorem slice2368to2432 : (List.range' 2368 64).filter selectPrime = [2383,2399,2411] := by
  have ht : List.range' 2368 64 = List.range' 2368 32 ++ List.range' 2400 32 :=
    (List.range'_append_1 (s:=2368) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2368to2400,slice2400to2432]
  all_goals rfl

private theorem slice2432to2496 : (List.range' 2432 64).filter selectPrime = [2437,2441,2447,2473,2477] := by
  have ht : List.range' 2432 64 = List.range' 2432 32 ++ List.range' 2464 32 :=
    (List.range'_append_1 (s:=2432) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2432to2464,slice2464to2496]
  all_goals rfl

private theorem slice2496to2560 : (List.range' 2496 64).filter selectPrime = [2503,2539,2549] := by
  have ht : List.range' 2496 64 = List.range' 2496 32 ++ List.range' 2528 32 :=
    (List.range'_append_1 (s:=2496) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2496to2528,slice2528to2560]
  all_goals rfl

private theorem slice2560to2624 : (List.range' 2560 64).filter selectPrime = [2579,2593,2609] := by
  have ht : List.range' 2560 64 = List.range' 2560 32 ++ List.range' 2592 32 :=
    (List.range'_append_1 (s:=2560) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2560to2592,slice2592to2624]
  all_goals rfl

private theorem slice2624to2688 : (List.range' 2624 64).filter selectPrime = [2657,2659,2683] := by
  have ht : List.range' 2624 64 = List.range' 2624 32 ++ List.range' 2656 32 :=
    (List.range'_append_1 (s:=2624) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2624to2656,slice2656to2688]
  all_goals rfl

private theorem slice2688to2752 : (List.range' 2688 64).filter selectPrime = [2713,2731] := by
  have ht : List.range' 2688 64 = List.range' 2688 32 ++ List.range' 2720 32 :=
    (List.range'_append_1 (s:=2688) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2688to2720,slice2720to2752]
  all_goals rfl

private theorem slice2752to2816 : (List.range' 2752 64).filter selectPrime = [2753,2767] := by
  have ht : List.range' 2752 64 = List.range' 2752 32 ++ List.range' 2784 32 :=
    (List.range'_append_1 (s:=2752) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2752to2784,slice2784to2816]
  all_goals rfl

private theorem slice2816to2880 : (List.range' 2816 64).filter selectPrime = [2819] := by
  have ht : List.range' 2816 64 = List.range' 2816 32 ++ List.range' 2848 32 :=
    (List.range'_append_1 (s:=2816) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2816to2848,slice2848to2880]
  all_goals rfl

private theorem slice2880to2944 : (List.range' 2880 64).filter selectPrime = [2939] := by
  have ht : List.range' 2880 64 = List.range' 2880 32 ++ List.range' 2912 32 :=
    (List.range'_append_1 (s:=2880) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2880to2912,slice2912to2944]
  all_goals rfl

private theorem slice2944to3008 : (List.range' 2944 64).filter selectPrime = [] := by
  have ht : List.range' 2944 64 = List.range' 2944 32 ++ List.range' 2976 32 :=
    (List.range'_append_1 (s:=2944) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice2944to2976,slice2976to3008]
  all_goals rfl

private theorem slice3008to3072 : (List.range' 3008 64).filter selectPrime = [3019,3023,3049,3061] := by
  have ht : List.range' 3008 64 = List.range' 3008 32 ++ List.range' 3040 32 :=
    (List.range'_append_1 (s:=3008) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3008to3040,slice3040to3072]
  all_goals rfl

private theorem slice3072to3136 : (List.range' 3072 64).filter selectPrime = [3109,3121] := by
  have ht : List.range' 3072 64 = List.range' 3072 32 ++ List.range' 3104 32 :=
    (List.range'_append_1 (s:=3072) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3072to3104,slice3104to3136]
  all_goals rfl

private theorem slice3136to3200 : (List.range' 3136 64).filter selectPrime = [3187] := by
  have ht : List.range' 3136 64 = List.range' 3136 32 ++ List.range' 3168 32 :=
    (List.range'_append_1 (s:=3136) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3136to3168,slice3168to3200]
  all_goals rfl

private theorem slice3200to3264 : (List.range' 3200 64).filter selectPrime = [3253] := by
  have ht : List.range' 3200 64 = List.range' 3200 32 ++ List.range' 3232 32 :=
    (List.range'_append_1 (s:=3200) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3200to3232,slice3232to3264]
  all_goals rfl

private theorem slice3264to3328 : (List.range' 3264 64).filter selectPrime = [] := by
  have ht : List.range' 3264 64 = List.range' 3264 32 ++ List.range' 3296 32 :=
    (List.range'_append_1 (s:=3264) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3264to3296,slice3296to3328]
  all_goals rfl

private theorem slice3328to3392 : (List.range' 3328 64).filter selectPrime = [3389] := by
  have ht : List.range' 3328 64 = List.range' 3328 32 ++ List.range' 3360 32 :=
    (List.range'_append_1 (s:=3328) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3328to3360,slice3360to3392]
  all_goals rfl

private theorem slice3392to3456 : (List.range' 3392 64).filter selectPrime = [] := by
  have ht : List.range' 3392 64 = List.range' 3392 32 ++ List.range' 3424 32 :=
    (List.range'_append_1 (s:=3392) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3392to3424,slice3424to3456]
  all_goals rfl

private theorem slice3456to3520 : (List.range' 3456 64).filter selectPrime = [3467] := by
  have ht : List.range' 3456 64 = List.range' 3456 32 ++ List.range' 3488 32 :=
    (List.range'_append_1 (s:=3456) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3456to3488,slice3488to3520]
  all_goals rfl

private theorem slice3520to3584 : (List.range' 3520 64).filter selectPrime = [3547] := by
  have ht : List.range' 3520 64 = List.range' 3520 32 ++ List.range' 3552 32 :=
    (List.range'_append_1 (s:=3520) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3520to3552,slice3552to3584]
  all_goals rfl

private theorem slice3584to3648 : (List.range' 3584 64).filter selectPrime = [3643] := by
  have ht : List.range' 3584 64 = List.range' 3584 32 ++ List.range' 3616 32 :=
    (List.range'_append_1 (s:=3584) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3584to3616,slice3616to3648]
  all_goals rfl

private theorem slice3648to3712 : (List.range' 3648 64).filter selectPrime = [3671,3691] := by
  have ht : List.range' 3648 64 = List.range' 3648 32 ++ List.range' 3680 32 :=
    (List.range'_append_1 (s:=3648) (m:=32) (n:=32)).symm
  rw [ht, List.filter_append,slice3648to3680,slice3680to3712]
  all_goals rfl

private theorem slice0to128 : (List.range' 0 128).filter selectPrime = [7,11,13,41,47,61,83,89,113] := by
  have ht : List.range' 0 128 = List.range' 0 64 ++ List.range' 64 64 :=
    (List.range'_append_1 (s:=0) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice0to64,slice64to128]
  all_goals rfl

private theorem slice128to256 : (List.range' 128 128).filter selectPrime = [] := by
  have ht : List.range' 128 128 = List.range' 128 64 ++ List.range' 192 64 :=
    (List.range'_append_1 (s:=128) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice128to192,slice192to256]
  all_goals rfl

private theorem slice256to384 : (List.range' 256 128).filter selectPrime = [293,311,331,379] := by
  have ht : List.range' 256 128 = List.range' 256 64 ++ List.range' 320 64 :=
    (List.range'_append_1 (s:=256) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice256to320,slice320to384]
  all_goals rfl

private theorem slice384to512 : (List.range' 384 128).filter selectPrime = [397,457,479,509] := by
  have ht : List.range' 384 128 = List.range' 384 64 ++ List.range' 448 64 :=
    (List.range'_append_1 (s:=384) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice384to448,slice448to512]
  all_goals rfl

private theorem slice512to640 : (List.range' 512 128).filter selectPrime = [571,607] := by
  have ht : List.range' 512 128 = List.range' 512 64 ++ List.range' 576 64 :=
    (List.range'_append_1 (s:=512) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice512to576,slice576to640]
  all_goals rfl

private theorem slice640to768 : (List.range' 640 128).filter selectPrime = [673,683,709,727,743] := by
  have ht : List.range' 640 128 = List.range' 640 64 ++ List.range' 704 64 :=
    (List.range'_append_1 (s:=640) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice640to704,slice704to768]
  all_goals rfl

private theorem slice768to896 : (List.range' 768 128).filter selectPrime = [787,887] := by
  have ht : List.range' 768 128 = List.range' 768 64 ++ List.range' 832 64 :=
    (List.range'_append_1 (s:=768) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice768to832,slice832to896]
  all_goals rfl

private theorem slice896to1024 : (List.range' 896 128).filter selectPrime = [953,1019] := by
  have ht : List.range' 896 128 = List.range' 896 64 ++ List.range' 960 64 :=
    (List.range'_append_1 (s:=896) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice896to960,slice960to1024]
  all_goals rfl

private theorem slice1024to1152 : (List.range' 1024 128).filter selectPrime = [1049,1123] := by
  have ht : List.range' 1024 128 = List.range' 1024 64 ++ List.range' 1088 64 :=
    (List.range'_append_1 (s:=1024) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1024to1088,slice1088to1152]
  all_goals rfl

private theorem slice1152to1280 : (List.range' 1152 128).filter selectPrime = [1153,1193,1229,1231,1237,1259] := by
  have ht : List.range' 1152 128 = List.range' 1152 64 ++ List.range' 1216 64 :=
    (List.range'_append_1 (s:=1152) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1152to1216,slice1216to1280]
  all_goals rfl

private theorem slice1280to1408 : (List.range' 1280 128).filter selectPrime = [1291,1321,1327] := by
  have ht : List.range' 1280 128 = List.range' 1280 64 ++ List.range' 1344 64 :=
    (List.range'_append_1 (s:=1280) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1280to1344,slice1344to1408]
  all_goals rfl

private theorem slice1408to1536 : (List.range' 1408 128).filter selectPrime = [1409,1429,1439,1487,1523,1531] := by
  have ht : List.range' 1408 128 = List.range' 1408 64 ++ List.range' 1472 64 :=
    (List.range'_append_1 (s:=1408) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1408to1472,slice1472to1536]
  all_goals rfl

private theorem slice1536to1664 : (List.range' 1536 128).filter selectPrime = [1579,1601] := by
  have ht : List.range' 1536 128 = List.range' 1536 64 ++ List.range' 1600 64 :=
    (List.range'_append_1 (s:=1536) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1536to1600,slice1600to1664]
  all_goals rfl

private theorem slice1664to1792 : (List.range' 1664 128).filter selectPrime = [1697,1723,1753,1777,1783,1789] := by
  have ht : List.range' 1664 128 = List.range' 1664 64 ++ List.range' 1728 64 :=
    (List.range'_append_1 (s:=1664) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1664to1728,slice1728to1792]
  all_goals rfl

private theorem slice1792to1920 : (List.range' 1792 128).filter selectPrime = [1867,1873,1877,1879,1907,1913] := by
  have ht : List.range' 1792 128 = List.range' 1792 64 ++ List.range' 1856 64 :=
    (List.range'_append_1 (s:=1792) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1792to1856,slice1856to1920]
  all_goals rfl

private theorem slice1920to2048 : (List.range' 1920 128).filter selectPrime = [1949,1979,1987] := by
  have ht : List.range' 1920 128 = List.range' 1920 64 ++ List.range' 1984 64 :=
    (List.range'_append_1 (s:=1920) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice1920to1984,slice1984to2048]
  all_goals rfl

private theorem slice2048to2176 : (List.range' 2048 128).filter selectPrime = [2131,2153] := by
  have ht : List.range' 2048 128 = List.range' 2048 64 ++ List.range' 2112 64 :=
    (List.range'_append_1 (s:=2048) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2048to2112,slice2112to2176]
  all_goals rfl

private theorem slice2176to2304 : (List.range' 2176 128).filter selectPrime = [2293] := by
  have ht : List.range' 2176 128 = List.range' 2176 64 ++ List.range' 2240 64 :=
    (List.range'_append_1 (s:=2176) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2176to2240,slice2240to2304]
  all_goals rfl

private theorem slice2304to2432 : (List.range' 2304 128).filter selectPrime = [2383,2399,2411] := by
  have ht : List.range' 2304 128 = List.range' 2304 64 ++ List.range' 2368 64 :=
    (List.range'_append_1 (s:=2304) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2304to2368,slice2368to2432]
  all_goals rfl

private theorem slice2432to2560 : (List.range' 2432 128).filter selectPrime = [2437,2441,2447,2473,2477,2503,2539,2549] := by
  have ht : List.range' 2432 128 = List.range' 2432 64 ++ List.range' 2496 64 :=
    (List.range'_append_1 (s:=2432) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2432to2496,slice2496to2560]
  all_goals rfl

private theorem slice2560to2688 : (List.range' 2560 128).filter selectPrime = [2579,2593,2609,2657,2659,2683] := by
  have ht : List.range' 2560 128 = List.range' 2560 64 ++ List.range' 2624 64 :=
    (List.range'_append_1 (s:=2560) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2560to2624,slice2624to2688]
  all_goals rfl

private theorem slice2688to2816 : (List.range' 2688 128).filter selectPrime = [2713,2731,2753,2767] := by
  have ht : List.range' 2688 128 = List.range' 2688 64 ++ List.range' 2752 64 :=
    (List.range'_append_1 (s:=2688) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2688to2752,slice2752to2816]
  all_goals rfl

private theorem slice2816to2944 : (List.range' 2816 128).filter selectPrime = [2819,2939] := by
  have ht : List.range' 2816 128 = List.range' 2816 64 ++ List.range' 2880 64 :=
    (List.range'_append_1 (s:=2816) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2816to2880,slice2880to2944]
  all_goals rfl

private theorem slice2944to3072 : (List.range' 2944 128).filter selectPrime = [3019,3023,3049,3061] := by
  have ht : List.range' 2944 128 = List.range' 2944 64 ++ List.range' 3008 64 :=
    (List.range'_append_1 (s:=2944) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice2944to3008,slice3008to3072]
  all_goals rfl

private theorem slice3072to3200 : (List.range' 3072 128).filter selectPrime = [3109,3121,3187] := by
  have ht : List.range' 3072 128 = List.range' 3072 64 ++ List.range' 3136 64 :=
    (List.range'_append_1 (s:=3072) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice3072to3136,slice3136to3200]
  all_goals rfl

private theorem slice3200to3328 : (List.range' 3200 128).filter selectPrime = [3253] := by
  have ht : List.range' 3200 128 = List.range' 3200 64 ++ List.range' 3264 64 :=
    (List.range'_append_1 (s:=3200) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice3200to3264,slice3264to3328]
  all_goals rfl

private theorem slice3328to3456 : (List.range' 3328 128).filter selectPrime = [3389] := by
  have ht : List.range' 3328 128 = List.range' 3328 64 ++ List.range' 3392 64 :=
    (List.range'_append_1 (s:=3328) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice3328to3392,slice3392to3456]
  all_goals rfl

private theorem slice3456to3584 : (List.range' 3456 128).filter selectPrime = [3467,3547] := by
  have ht : List.range' 3456 128 = List.range' 3456 64 ++ List.range' 3520 64 :=
    (List.range'_append_1 (s:=3456) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice3456to3520,slice3520to3584]
  all_goals rfl

private theorem slice3584to3712 : (List.range' 3584 128).filter selectPrime = [3643,3671,3691] := by
  have ht : List.range' 3584 128 = List.range' 3584 64 ++ List.range' 3648 64 :=
    (List.range'_append_1 (s:=3584) (m:=64) (n:=64)).symm
  rw [ht, List.filter_append,slice3584to3648,slice3648to3712]
  all_goals rfl

private theorem slice0to256 : (List.range' 0 256).filter selectPrime = [7,11,13,41,47,61,83,89,113] := by
  have ht : List.range' 0 256 = List.range' 0 128 ++ List.range' 128 128 :=
    (List.range'_append_1 (s:=0) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice0to128,slice128to256]
  all_goals rfl

private theorem slice256to512 : (List.range' 256 256).filter selectPrime = [293,311,331,379,397,457,479,509] := by
  have ht : List.range' 256 256 = List.range' 256 128 ++ List.range' 384 128 :=
    (List.range'_append_1 (s:=256) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice256to384,slice384to512]
  all_goals rfl

private theorem slice512to768 : (List.range' 512 256).filter selectPrime = [571,607,673,683,709,727,743] := by
  have ht : List.range' 512 256 = List.range' 512 128 ++ List.range' 640 128 :=
    (List.range'_append_1 (s:=512) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice512to640,slice640to768]
  all_goals rfl

private theorem slice768to1024 : (List.range' 768 256).filter selectPrime = [787,887,953,1019] := by
  have ht : List.range' 768 256 = List.range' 768 128 ++ List.range' 896 128 :=
    (List.range'_append_1 (s:=768) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice768to896,slice896to1024]
  all_goals rfl

private theorem slice1024to1280 : (List.range' 1024 256).filter selectPrime = [1049,1123,1153,1193,1229,1231,1237,1259] := by
  have ht : List.range' 1024 256 = List.range' 1024 128 ++ List.range' 1152 128 :=
    (List.range'_append_1 (s:=1024) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice1024to1152,slice1152to1280]
  all_goals rfl

private theorem slice1280to1536 : (List.range' 1280 256).filter selectPrime = [1291,1321,1327,1409,1429,1439,1487,1523,1531] := by
  have ht : List.range' 1280 256 = List.range' 1280 128 ++ List.range' 1408 128 :=
    (List.range'_append_1 (s:=1280) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice1280to1408,slice1408to1536]
  all_goals rfl

private theorem slice1536to1792 : (List.range' 1536 256).filter selectPrime = [1579,1601,1697,1723,1753,1777,1783,1789] := by
  have ht : List.range' 1536 256 = List.range' 1536 128 ++ List.range' 1664 128 :=
    (List.range'_append_1 (s:=1536) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice1536to1664,slice1664to1792]
  all_goals rfl

private theorem slice1792to2048 : (List.range' 1792 256).filter selectPrime = [1867,1873,1877,1879,1907,1913,1949,1979,1987] := by
  have ht : List.range' 1792 256 = List.range' 1792 128 ++ List.range' 1920 128 :=
    (List.range'_append_1 (s:=1792) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice1792to1920,slice1920to2048]
  all_goals rfl

private theorem slice2048to2304 : (List.range' 2048 256).filter selectPrime = [2131,2153,2293] := by
  have ht : List.range' 2048 256 = List.range' 2048 128 ++ List.range' 2176 128 :=
    (List.range'_append_1 (s:=2048) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice2048to2176,slice2176to2304]
  all_goals rfl

private theorem slice2304to2560 : (List.range' 2304 256).filter selectPrime = [2383,2399,2411,2437,2441,2447,2473,2477,2503,2539,2549] := by
  have ht : List.range' 2304 256 = List.range' 2304 128 ++ List.range' 2432 128 :=
    (List.range'_append_1 (s:=2304) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice2304to2432,slice2432to2560]
  all_goals rfl

private theorem slice2560to2816 : (List.range' 2560 256).filter selectPrime = [2579,2593,2609,2657,2659,2683,2713,2731,2753,2767] := by
  have ht : List.range' 2560 256 = List.range' 2560 128 ++ List.range' 2688 128 :=
    (List.range'_append_1 (s:=2560) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice2560to2688,slice2688to2816]
  all_goals rfl

private theorem slice2816to3072 : (List.range' 2816 256).filter selectPrime = [2819,2939,3019,3023,3049,3061] := by
  have ht : List.range' 2816 256 = List.range' 2816 128 ++ List.range' 2944 128 :=
    (List.range'_append_1 (s:=2816) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice2816to2944,slice2944to3072]
  all_goals rfl

private theorem slice3072to3328 : (List.range' 3072 256).filter selectPrime = [3109,3121,3187,3253] := by
  have ht : List.range' 3072 256 = List.range' 3072 128 ++ List.range' 3200 128 :=
    (List.range'_append_1 (s:=3072) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice3072to3200,slice3200to3328]
  all_goals rfl

private theorem slice3328to3584 : (List.range' 3328 256).filter selectPrime = [3389,3467,3547] := by
  have ht : List.range' 3328 256 = List.range' 3328 128 ++ List.range' 3456 128 :=
    (List.range'_append_1 (s:=3328) (m:=128) (n:=128)).symm
  rw [ht, List.filter_append,slice3328to3456,slice3456to3584]
  all_goals rfl

private theorem slice3584to3715 : (List.range' 3584 131).filter selectPrime = [3643,3671,3691] := by
  have ht : List.range' 3584 131 = List.range' 3584 128 ++ List.range' 3712 3 :=
    (List.range'_append_1 (s:=3584) (m:=128) (n:=3)).symm
  rw [ht, List.filter_append,slice3584to3712,slice3712to3715]
  all_goals rfl

private theorem slice0to512 : (List.range' 0 512).filter selectPrime = [7,11,13,41,47,61,83,89,113,293,311,331,379,397,457,479,509] := by
  have ht : List.range' 0 512 = List.range' 0 256 ++ List.range' 256 256 :=
    (List.range'_append_1 (s:=0) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice0to256,slice256to512]
  all_goals rfl

private theorem slice512to1024 : (List.range' 512 512).filter selectPrime = [571,607,673,683,709,727,743,787,887,953,1019] := by
  have ht : List.range' 512 512 = List.range' 512 256 ++ List.range' 768 256 :=
    (List.range'_append_1 (s:=512) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice512to768,slice768to1024]
  all_goals rfl

private theorem slice1024to1536 : (List.range' 1024 512).filter selectPrime = [1049,1123,1153,1193,1229,1231,1237,1259,1291,1321,1327,1409,1429,1439,1487,1523,1531] := by
  have ht : List.range' 1024 512 = List.range' 1024 256 ++ List.range' 1280 256 :=
    (List.range'_append_1 (s:=1024) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice1024to1280,slice1280to1536]
  all_goals rfl

private theorem slice1536to2048 : (List.range' 1536 512).filter selectPrime = [1579,1601,1697,1723,1753,1777,1783,1789,1867,1873,1877,1879,1907,1913,1949,1979,1987] := by
  have ht : List.range' 1536 512 = List.range' 1536 256 ++ List.range' 1792 256 :=
    (List.range'_append_1 (s:=1536) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice1536to1792,slice1792to2048]
  all_goals rfl

private theorem slice2048to2560 : (List.range' 2048 512).filter selectPrime = [2131,2153,2293,2383,2399,2411,2437,2441,2447,2473,2477,2503,2539,2549] := by
  have ht : List.range' 2048 512 = List.range' 2048 256 ++ List.range' 2304 256 :=
    (List.range'_append_1 (s:=2048) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice2048to2304,slice2304to2560]
  all_goals rfl

private theorem slice2560to3072 : (List.range' 2560 512).filter selectPrime = [2579,2593,2609,2657,2659,2683,2713,2731,2753,2767,2819,2939,3019,3023,3049,3061] := by
  have ht : List.range' 2560 512 = List.range' 2560 256 ++ List.range' 2816 256 :=
    (List.range'_append_1 (s:=2560) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice2560to2816,slice2816to3072]
  all_goals rfl

private theorem slice3072to3584 : (List.range' 3072 512).filter selectPrime = [3109,3121,3187,3253,3389,3467,3547] := by
  have ht : List.range' 3072 512 = List.range' 3072 256 ++ List.range' 3328 256 :=
    (List.range'_append_1 (s:=3072) (m:=256) (n:=256)).symm
  rw [ht, List.filter_append,slice3072to3328,slice3328to3584]
  all_goals rfl

private theorem slice0to1024 : (List.range' 0 1024).filter selectPrime = [7,11,13,41,47,61,83,89,113,293,311,331,379,397,457,479,509,571,607,673,683,709,727,743,787,887,953,1019] := by
  have ht : List.range' 0 1024 = List.range' 0 512 ++ List.range' 512 512 :=
    (List.range'_append_1 (s:=0) (m:=512) (n:=512)).symm
  rw [ht, List.filter_append,slice0to512,slice512to1024]
  all_goals rfl

private theorem slice1024to2048 : (List.range' 1024 1024).filter selectPrime = [1049,1123,1153,1193,1229,1231,1237,1259,1291,1321,1327,1409,1429,1439,1487,1523,1531,1579,1601,1697,1723,1753,1777,1783,1789,1867,1873,1877,1879,1907,1913,1949,1979,1987] := by
  have ht : List.range' 1024 1024 = List.range' 1024 512 ++ List.range' 1536 512 :=
    (List.range'_append_1 (s:=1024) (m:=512) (n:=512)).symm
  rw [ht, List.filter_append,slice1024to1536,slice1536to2048]
  all_goals rfl

private theorem slice2048to3072 : (List.range' 2048 1024).filter selectPrime = [2131,2153,2293,2383,2399,2411,2437,2441,2447,2473,2477,2503,2539,2549,2579,2593,2609,2657,2659,2683,2713,2731,2753,2767,2819,2939,3019,3023,3049,3061] := by
  have ht : List.range' 2048 1024 = List.range' 2048 512 ++ List.range' 2560 512 :=
    (List.range'_append_1 (s:=2048) (m:=512) (n:=512)).symm
  rw [ht, List.filter_append,slice2048to2560,slice2560to3072]
  all_goals rfl

private theorem slice3072to3715 : (List.range' 3072 643).filter selectPrime = [3109,3121,3187,3253,3389,3467,3547,3643,3671,3691] := by
  have ht : List.range' 3072 643 = List.range' 3072 512 ++ List.range' 3584 131 :=
    (List.range'_append_1 (s:=3072) (m:=512) (n:=131)).symm
  rw [ht, List.filter_append,slice3072to3584,slice3584to3715]
  all_goals rfl

private theorem slice0to2048 : (List.range' 0 2048).filter selectPrime = [7,11,13,41,47,61,83,89,113,293,311,331,379,397,457,479,509,571,607,673,683,709,727,743,787,887,953,1019,1049,1123,1153,1193,1229,1231,1237,1259,1291,1321,1327,1409,1429,1439,1487,1523,1531,1579,1601,1697,1723,1753,1777,1783,1789,1867,1873,1877,1879,1907,1913,1949,1979,1987] := by
  have ht : List.range' 0 2048 = List.range' 0 1024 ++ List.range' 1024 1024 :=
    (List.range'_append_1 (s:=0) (m:=1024) (n:=1024)).symm
  rw [ht, List.filter_append,slice0to1024,slice1024to2048]
  all_goals rfl

private theorem slice2048to3715 : (List.range' 2048 1667).filter selectPrime = [2131,2153,2293,2383,2399,2411,2437,2441,2447,2473,2477,2503,2539,2549,2579,2593,2609,2657,2659,2683,2713,2731,2753,2767,2819,2939,3019,3023,3049,3061,3109,3121,3187,3253,3389,3467,3547,3643,3671,3691] := by
  have ht : List.range' 2048 1667 = List.range' 2048 1024 ++ List.range' 3072 643 :=
    (List.range'_append_1 (s:=2048) (m:=1024) (n:=643)).symm
  rw [ht, List.filter_append,slice2048to3072,slice3072to3715]
  all_goals rfl

private theorem slice0to3715 : (List.range' 0 3715).filter selectPrime = [7,11,13,41,47,61,83,89,113,293,311,331,379,397,457,479,509,571,607,673,683,709,727,743,787,887,953,1019,1049,1123,1153,1193,1229,1231,1237,1259,1291,1321,1327,1409,1429,1439,1487,1523,1531,1579,1601,1697,1723,1753,1777,1783,1789,1867,1873,1877,1879,1907,1913,1949,1979,1987,2131,2153,2293,2383,2399,2411,2437,2441,2447,2473,2477,2503,2539,2549,2579,2593,2609,2657,2659,2683,2713,2731,2753,2767,2819,2939,3019,3023,3049,3061,3109,3121,3187,3253,3389,3467,3547,3643,3671,3691] := by
  have ht : List.range' 0 3715 = List.range' 0 2048 ++ List.range' 2048 1667 :=
    (List.range'_append_1 (s:=0) (m:=2048) (n:=1667)).symm
  rw [ht, List.filter_append,slice0to2048,slice2048to3715]
  all_goals rfl

/-- The numerical certificate contains precisely the possible split primes and
the unique ramified prime under the actual field's Minkowski bound. -/
theorem witness_support : witnesses.map Witness.prime =
    (List.range 3715).filter selectPrime := by
  rw [List.range_eq_range', slice0to3715]
  rfl

noncomputable section
open NumberField
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

theorem has_all_required_norms (hζ : IsPrimitiveRoot ζ 311) (l : ℕ)
    (hl : l.Prime) (hb : l ≤ 3714) (hs : l=311 ∨ l^62%311=1) :
    ∃ a : 𝓞 (weight63FixedField 311 K), (Algebra.norm ℤ a).natAbs=l := by
  have hm : l ∈ witnesses.map Witness.prime := by
    rw [witness_support]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [selectPrime, hl, hs]⟩
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
  exact ⟨integerValue hζ w.v, (norm_witness hζ w hw).trans he⟩

#print axioms witness_support
#print axioms has_all_required_norms
end
end K124.Period311
