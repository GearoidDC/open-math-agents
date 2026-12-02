import OMAReductions.R_mse_2410720_R1

/- The reduction author's desk note 902720 records the bounded computational
check. The witness table below supplies its kernel-checked certificate. -/
namespace SquareSumCertificate

private def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]

private def hit (m : ℕ) := divisors.any (fun d => decide (m % d = 0))

set_option maxRecDepth 8192 in
private theorem all_hit : (List.range' 2 1999).all hit = true := by decide +kernel

private def primeTest (q : ℕ) : Bool :=
  decide (2 ≤ q ∧ q.sqrt ≤ 2000) && divisors.all (fun d => decide (q % d ≠ 0 ∨ d = q))

private theorem primeTest_sound {q : ℕ} (h : primeTest q = true) : q.Prime := by
  obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq, hs⟩ := of_decide_eq_true hb
  refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
  intro m hm hmq hdvd
  have hr : m ∈ List.range' 2 1999 := List.mem_range'_1.mpr ⟨hm, by omega⟩
  have hh := List.all_eq_true.mp all_hit m hr
  obtain ⟨d, hd, hdm⟩ := List.any_eq_true.mp hh
  have hdvdm : d ∣ m := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdm)
  have hn := of_decide_eq_true (List.all_eq_true.mp ht d hd)
  rcases hn with hmod | heq
  · exact hmod (Nat.mod_eq_zero_of_dvd (dvd_trans hdvdm hdvd))
  · have := Nat.le_of_dvd (by omega : 0 < m) hdvdm
    have := Nat.sqrt_lt_self (by omega : 1 < q)
    omega

private def valid (m e : ℕ) : Bool :=
  decide (0 < e ∧ e < m ∧ primeTest (m^2 + e^2) = true)

private def rows : ℕ → List ℕ → Bool
  | _, [] => true
  | m, e :: es => valid m e && rows (m+1) es

private def Covers (lo hi : ℕ) := ∀ m : ℕ, lo ≤ m → m < hi →
  ∃ e : ℕ, 0 < e ∧ e < m ∧ (m^2 + e^2).Prime

private theorem ofRows (lo : ℕ) (es : List ℕ) (ok : rows lo es = true) :
    Covers lo (lo + es.length) := by
  induction es generalizing lo with
  | nil => intro m hm he; simp at he; omega
  | cons e es ih =>
    obtain ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp ok
    intro m hm he
    by_cases h : m = lo
    · subst m
      obtain ⟨hp, hl, hprime⟩ := of_decide_eq_true hw
      exact ⟨e, hp, hl, primeTest_sound hprime⟩
    · apply ih (lo + 1) ht m (by omega)
      simp only [List.length_cons] at he
      omega

private theorem join {lo mid hi : ℕ} (a : Covers lo mid) (b : Covers mid hi) : Covers lo hi :=
  fun m hm he => if h : m < mid then a m hm h else b m (by omega) he

set_option maxRecDepth 4096 in
private theorem from2 : Covers 2 34 :=
  ofRows 2 [1, 2, 1, 2, 1, 2, 3, 4, 1, 4, 7, 2, 1, 2, 1, 2, 5, 6, 1, 4, 5, 8, 1, 4, 1, 2, 5, 4, 11, 4, 3, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from34 : Covers 34 66 :=
  ofRows 34 [5, 2, 1, 2, 3, 10, 1, 4, 5, 8, 9, 2, 5, 2, 13, 4, 7, 4, 3, 10, 1, 4, 1, 2, 3, 6, 13, 10, 3, 32, 9, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from66 : Covers 66 98 :=
  ofRows 66 [1, 2, 5, 10, 3, 6, 5, 2, 1, 4, 5, 10, 7, 4, 7, 4, 3, 18, 1, 2, 9, 2, 3, 4, 1, 4, 7, 8, 1, 2, 5, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from98 : Covers 98 130 :=
  ofRows 98 [3, 4, 3, 10, 5, 2, 11, 26, 5, 10, 5, 4, 1, 10, 3, 18, 35, 2, 1, 2, 3, 4, 1, 4, 13, 8, 1, 2, 1, 8, 7, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from130 : Covers 130 162 :=
  ofRows 130 [1, 16, 5, 10, 1, 2, 5, 2, 5, 10, 3, 40, 3, 10, 11, 6, 1, 2, 5, 14, 1, 4, 23, 8, 5, 2, 1, 10, 5, 16, 1, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from162 : Covers 162 194 :=
  ofRows 162 [7, 2, 5, 4, 5, 2, 13, 6, 1, 14, 7, 10, 19, 6, 1, 2, 17, 4, 1, 6, 5, 2, 1, 6, 25, 10, 3, 16, 3, 4, 7, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from194 : Covers 194 226 :=
  ofRows 194 [9, 16, 25, 8, 5, 16, 3, 14, 3, 2, 1, 6, 1, 2, 7, 6, 1, 4, 3, 8, 5, 2, 5, 2, 3, 4, 3, 4, 7, 18, 1, 14] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from226 : Covers 226 258 :=
  ofRows 226 [9, 8, 5, 4, 1, 4, 5, 2, 11, 2, 1, 10, 13, 10, 1, 16, 3, 2, 5, 2, 11, 12, 7, 4, 1, 14, 17, 2, 19, 2, 1, 18] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from258 : Covers 258 290 :=
  ofRows 258 [13, 10, 1, 20, 5, 8, 1, 2, 11, 2, 5, 10, 1, 6, 15, 20, 19, 2, 19, 2, 15, 20, 1, 4, 5, 8, 1, 14, 15, 2, 17, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from290 : Covers 290 322 :=
  ofRows 290 [9, 4, 7, 2, 5, 4, 5, 20, 3, 4, 1, 4, 5, 2, 15, 8, 1, 2, 3, 10, 7, 4, 5, 2, 1, 4, 5, 2, 5, 6, 3, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from322 : Covers 322 354 :=
  ofRows 322 [25, 8, 11, 12, 1, 8, 5, 16, 7, 6, 3, 10, 5, 4, 5, 20, 5, 10, 1, 10, 5, 18, 5, 8, 9, 2, 23, 14, 1, 4, 7, 8] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from354 : Covers 354 386 :=
  ofRows 354 [25, 4, 5, 2, 3, 10, 13, 4, 13, 20, 15, 4, 5, 8, 3, 4, 7, 20, 7, 2, 5, 2, 11, 8, 13, 6, 3, 4, 3, 12, 1, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from386 : Covers 386 418 :=
  ofRows 386 [1, 20, 15, 4, 17, 4, 5, 20, 9, 4, 1, 18, 5, 16, 1, 4, 13, 2, 11, 8, 1, 2, 47, 6, 3, 4, 3, 8, 11, 14, 5, 20] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from418 : Covers 418 450 :=
  ofRows 418 [5, 14, 1, 4, 3, 2, 5, 2, 5, 2, 17, 4, 1, 6, 5, 12, 9, 2, 1, 8, 13, 4, 1, 10, 5, 28, 1, 14, 5, 2, 3, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from450 : Covers 450 482 :=
  ofRows 450 [7, 4, 5, 2, 9, 2, 11, 12, 5, 40, 9, 6, 13, 2, 1, 8, 1, 12, 17, 4, 1, 10, 3, 10, 1, 2, 5, 2, 5, 14, 7, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from482 : Covers 482 514 :=
  ofRows 482 [3, 2, 5, 4, 31, 2, 13, 4, 1, 6, 25, 10, 11, 2, 1, 8, 17, 4, 7, 14, 3, 2, 5, 18, 9, 2, 7, 14, 13, 24, 3, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from514 : Covers 514 546 :=
  ofRows 514 [5, 4, 5, 8, 13, 4, 17, 14, 7, 10, 11, 4, 15, 8, 5, 4, 3, 14, 13, 2, 19, 8, 1, 8, 3, 6, 7, 6, 3, 10, 1, 6] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from546 : Covers 546 578 :=
  ofRows 546 [11, 2, 17, 10, 9, 4, 5, 8, 5, 4, 1, 8, 13, 6, 11, 14, 7, 22, 19, 8, 11, 8, 3, 6, 1, 4, 3, 2, 9, 4, 1, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from578 : Covers 578 610 :=
  ofRows 578 [3, 10, 11, 10, 7, 30, 1, 4, 11, 18, 5, 16, 7, 10, 45, 2, 1, 4, 9, 10, 3, 10, 7, 4, 5, 28, 11, 2, 5, 2, 3, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from610 : Covers 610 642 :=
  ofRows 610 [7, 6, 13, 2, 5, 2, 15, 8, 5, 10, 9, 4, 15, 2, 5, 14, 15, 32, 3, 4, 23, 10, 3, 8, 1, 4, 1, 10, 23, 4, 3, 26] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from642 : Covers 642 674 :=
  ofRows 642 [5, 20, 1, 8, 1, 10, 5, 14, 7, 50, 13, 12, 1, 16, 19, 28, 5, 4, 7, 6, 3, 2, 15, 2, 19, 2, 7, 14, 19, 4, 5, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from674 : Covers 674 706 :=
  ofRows 674 [1, 16, 5, 2, 37, 16, 1, 10, 3, 8, 5, 2, 1, 20, 3, 4, 1, 4, 7, 10, 15, 6, 1, 10, 3, 4, 1, 4, 7, 2, 1, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from706 : Covers 706 738 :=
  ofRows 706 [5, 2, 25, 6, 7, 4, 7, 2, 1, 6, 1, 2, 13, 4, 11, 20, 5, 10, 5, 4, 25, 10, 15, 4, 7, 16, 5, 22, 11, 26, 5, 8] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from738 : Covers 738 770 :=
  ofRows 738 [13, 4, 1, 4, 13, 2, 5, 2, 15, 10, 3, 10, 1, 4, 7, 2, 5, 2, 11, 38, 13, 26, 1, 20, 7, 2, 1, 8, 9, 2, 7, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from770 : Covers 770 802 :=
  ofRows 770 [19, 4, 5, 8, 25, 4, 5, 8, 5, 4, 1, 6, 5, 8, 1, 2, 11, 2, 13, 10, 7, 4, 13, 8, 19, 2, 25, 10, 5, 6, 3, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from802 : Covers 802 834 :=
  ofRows 802 [3, 10, 11, 2, 5, 20, 7, 26, 11, 44, 3, 2, 19, 8, 1, 8, 3, 4, 11, 4, 17, 2, 21, 16, 1, 2, 5, 6, 11, 10, 5, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from834 : Covers 834 866 :=
  ofRows 834 [5, 6, 9, 2, 5, 6, 13, 24, 5, 8, 9, 2, 41, 2, 7, 10, 3, 20, 5, 2, 25, 4, 5, 10, 37, 4, 1, 4, 5, 8, 1, 16] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from866 : Covers 866 898 :=
  ofRows 866 [9, 8, 27, 14, 23, 10, 7, 20, 5, 16, 41, 12, 5, 4, 23, 4, 17, 2, 5, 14, 15, 8, 5, 10, 1, 10, 7, 10, 29, 6, 15, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from898 : Covers 898 930 :=
  ofRows 898 [7, 4, 7, 14, 3, 2, 11, 2, 1, 8, 5, 10, 1, 14, 5, 8, 5, 32, 21, 10, 23, 14, 1, 44, 3, 18, 29, 4, 25, 8, 13, 40] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from930 : Covers 930 962 :=
  ofRows 930 [1, 4, 13, 10, 5, 2, 1, 12, 15, 14, 11, 4, 13, 8, 5, 2, 1, 12, 7, 10, 1, 20, 3, 2, 5, 6, 15, 10, 3, 10, 1, 24] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from962 : Covers 962 994 :=
  ofRows 962 [5, 2, 11, 4, 1, 2, 3, 10, 7, 4, 7, 2, 11, 8, 9, 18, 25, 10, 11, 10, 3, 2, 11, 6, 1, 10, 7, 6, 7, 4, 17, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from994 : Covers 994 1026 :=
  ofRows 994 [5, 12, 29, 2, 13, 4, 9, 4, 7, 12, 1, 22, 15, 8, 5, 4, 1, 4, 13, 12, 5, 4, 11, 8, 5, 16, 7, 26, 5, 28, 5, 12] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1026 : Covers 1026 1058 :=
  ofRows 1026 [11, 2, 3, 26, 7, 4, 7, 20, 19, 2, 1, 8, 5, 10, 9, 26, 7, 30, 5, 4, 11, 20, 3, 24, 13, 14, 17, 10, 1, 2, 19, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1058 : Covers 1058 1090 :=
  ofRows 1058 [5, 16, 1, 26, 23, 18, 9, 4, 1, 10, 17, 4, 1, 10, 3, 2, 11, 2, 21, 8, 3, 16, 1, 14, 23, 2, 19, 16, 5, 2, 3, 14] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1090 : Covers 1090 1122 :=
  ofRows 1090 [7, 10, 17, 30, 1, 8, 1, 10, 5, 16, 7, 10, 3, 20, 19, 2, 1, 20, 7, 4, 11, 14, 3, 8, 9, 12, 19, 2, 15, 4, 17, 14] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1122 : Covers 1122 1154 :=
  ofRows 1122 [13, 2, 1, 26, 9, 8, 5, 20, 7, 4, 3, 8, 5, 14, 19, 20, 5, 4, 1, 16, 15, 20, 1, 2, 1, 8, 5, 10, 1, 6, 37, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1154 : Covers 1154 1186 :=
  ofRows 1154 [19, 46, 1, 2, 23, 6, 7, 4, 15, 10, 31, 18, 5, 8, 27, 4, 11, 20, 17, 100, 1, 2, 1, 2, 7, 16, 7, 4, 35, 2, 1, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1186 : Covers 1186 1218 :=
  ofRows 1186 [9, 8, 5, 24, 3, 10, 17, 30, 5, 2, 5, 2, 5, 14, 31, 6, 13, 2, 15, 12, 5, 22, 23, 4, 1, 6, 5, 8, 15, 34, 11, 8] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1218 : Covers 1218 1250 :=
  ofRows 1218 [5, 26, 9, 10, 3, 10, 25, 12, 21, 20, 3, 6, 11, 4, 5, 20, 9, 2, 25, 2, 7, 4, 9, 16, 5, 20, 1, 14, 1, 2, 25, 6] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1250 : Covers 1250 1282 :=
  ofRows 1250 [27, 4, 3, 8, 25, 2, 5, 2, 3, 20, 19, 4, 3, 2, 5, 4, 29, 10, 3, 4, 13, 6, 7, 10, 1, 2, 1, 10, 17, 30, 13, 16] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1282 : Covers 1282 1314 :=
  ofRows 1282 [13, 8, 55, 2, 11, 28, 15, 6, 1, 10, 5, 32, 1, 8, 5, 22, 5, 16, 3, 6, 17, 8, 5, 4, 1, 18, 17, 4, 3, 34, 13, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1314 : Covers 1314 1346 :=
  ofRows 1314 [1, 2, 1, 10, 17, 14, 1, 4, 43, 32, 1, 2, 5, 10, 17, 34, 13, 26, 47, 8, 11, 4, 9, 2, 7, 6, 1, 40, 3, 18, 5, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1346 : Covers 1346 1378 :=
  ofRows 1346 [11, 2, 13, 20, 1, 4, 5, 2, 1, 4, 5, 8, 5, 20, 3, 36, 7, 2, 15, 2, 1, 2, 5, 4, 7, 16, 5, 20, 1, 4, 1, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1378 : Covers 1378 1410 :=
  ofRows 1378 [3, 16, 11, 14, 5, 2, 5, 18, 5, 8, 5, 34, 3, 4, 7, 2, 1, 2, 11, 10, 13, 10, 3, 4, 5, 48, 5, 2, 1, 8, 13, 6] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1410 : Covers 1410 1442 :=
  ofRows 1410 [1, 6, 15, 2, 45, 2, 1, 12, 3, 14, 1, 4, 13, 2, 5, 16, 29, 8, 13, 6, 1, 14, 15, 8, 1, 16, 11, 20, 3, 4, 1, 14] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1442 : Covers 1442 1474 :=
  ofRows 1442 [13, 2, 9, 6, 31, 2, 3, 20, 7, 4, 13, 10, 5, 4, 1, 2, 7, 4, 1, 10, 7, 12, 11, 8, 5, 2, 37, 10, 17, 14, 7, 22] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1474 : Covers 1474 1506 :=
  ofRows 1474 [5, 2, 19, 10, 5, 4, 9, 14, 17, 12, 11, 16, 9, 8, 5, 14, 17, 26, 5, 8, 1, 14, 19, 2, 13, 10, 37, 6, 3, 22, 1, 38] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1506 : Covers 1506 1538 :=
  ofRows 1506 [19, 2, 5, 4, 11, 4, 5, 8, 5, 16, 11, 2, 5, 4, 7, 10, 3, 2, 1, 2, 19, 2, 3, 16, 13, 6, 5, 2, 19, 26, 25, 8] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1538 : Covers 1538 1570 :=
  ofRows 1538 [5, 4, 3, 6, 5, 2, 9, 4, 1, 30, 7, 14, 1, 10, 5, 20, 25, 18, 1, 10, 5, 10, 7, 6, 7, 8, 1, 18, 1, 8, 3, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1570 : Covers 1570 1602 :=
  ofRows 1570 [1, 26, 7, 8, 15, 32, 1, 8, 23, 10, 1, 4, 3, 10, 19, 2, 1, 28, 5, 4, 11, 16, 15, 2, 11, 2, 31, 32, 15, 14, 7, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1602 : Covers 1602 1634 :=
  ofRows 1602 [25, 12, 11, 8, 31, 18, 13, 4, 11, 4, 3, 2, 1, 12, 1, 20, 13, 6, 29, 4, 13, 8, 11, 8, 35, 2, 5, 10, 3, 16, 23, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1634 : Covers 1634 1666 :=
  ofRows 1634 [15, 8, 9, 2, 25, 4, 1, 10, 5, 2, 1, 2, 9, 2, 3, 20, 17, 4, 3, 8, 1, 8, 5, 28, 3, 46, 1, 4, 17, 20, 1, 14] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1666 : Covers 1666 1698 :=
  ofRows 1666 [9, 10, 37, 4, 13, 10, 3, 2, 1, 8, 1, 8, 7, 26, 13, 4, 3, 8, 1, 18, 1, 8, 17, 14, 7, 14, 35, 58, 31, 2, 11, 8] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1698 : Covers 1698 1730 :=
  ofRows 1698 [5, 40, 1, 34, 3, 10, 11, 2, 5, 8, 5, 14, 13, 4, 5, 38, 15, 32, 1, 10, 7, 4, 9, 6, 25, 2, 9, 8, 25, 8, 23, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1730 : Covers 1730 1762 :=
  ofRows 1730 [3, 4, 3, 8, 5, 16, 1, 8, 3, 4, 13, 16, 3, 10, 21, 4, 35, 8, 3, 16, 3, 4, 5, 2, 15, 2, 1, 2, 7, 10, 7, 44] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1762 : Covers 1762 1794 :=
  ofRows 1762 [5, 2, 5, 4, 1, 28, 3, 10, 31, 4, 3, 2, 1, 12, 5, 10, 3, 26, 7, 4, 23, 18, 1, 2, 5, 10, 37, 6, 1, 4, 5, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1794 : Covers 1794 1826 :=
  ofRows 1794 [1, 4, 11, 10, 3, 6, 13, 6, 7, 28, 5, 2, 29, 10, 17, 14, 3, 4, 7, 8, 15, 26, 1, 30, 5, 4, 17, 4, 7, 12, 1, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1826 : Covers 1826 1858 :=
  ofRows 1826 [5, 20, 5, 26, 13, 26, 7, 8, 11, 12, 19, 18, 3, 14, 3, 10, 37, 8, 5, 4, 15, 22, 17, 10, 1, 4, 23, 2, 29, 4, 9, 2] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1858 : Covers 1858 1890 :=
  ofRows 1858 [13, 4, 1, 6, 3, 38, 15, 2, 11, 8, 13, 16, 1, 16, 17, 20, 19, 8, 1, 22, 5, 6, 7, 14, 13, 2, 1, 2, 11, 8, 3, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1890 : Covers 1890 1922 :=
  ofRows 1890 [17, 6, 25, 50, 1, 12, 25, 2, 17, 10, 9, 6, 5, 8, 19, 2, 11, 18, 13, 4, 1, 34, 3, 22, 5, 8, 15, 10, 13, 4, 1, 4] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1922 : Covers 1922 1954 :=
  ofRows 1922 [5, 2, 35, 2, 5, 12, 5, 10, 13, 10, 5, 10, 9, 32, 51, 10, 23, 6, 1, 4, 15, 8, 5, 4, 29, 20, 5, 6, 11, 6, 7, 10] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1954 : Covers 1954 1986 :=
  ofRows 1954 [11, 2, 19, 2, 15, 14, 9, 4, 37, 10, 1, 4, 1, 8, 13, 6, 1, 20, 15, 10, 1, 16, 9, 10, 5, 14, 1, 10, 7, 20, 15, 8] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem from1986 : Covers 1986 2001 :=
  ofRows 1986 [19, 2, 27, 10, 1, 6, 7, 8, 5, 8, 21, 8, 5, 4, 9] (by decide +kernel)

theorem covered : Covers 2 2001 :=
  (join (join (join (join (join from2 (join from34 from66)) (join (join from98 from130) (join from162 from194))) (join (join (join from226 from258) (join from290 from322)) (join (join from354 from386) (join from418 from450)))) (join (join (join (join from482 from514) (join from546 from578)) (join (join from610 from642) (join from674 from706))) (join (join (join from738 from770) (join from802 from834)) (join (join from866 from898) (join from930 from962))))) (join (join (join (join (join from994 from1026) (join from1058 from1090)) (join (join from1122 from1154) (join from1186 from1218))) (join (join (join from1250 from1282) (join from1314 from1346)) (join (join from1378 from1410) (join from1442 from1474)))) (join (join (join (join from1506 from1538) (join from1570 from1602)) (join (join from1634 from1666) (join from1698 from1730))) (join (join (join from1762 from1794) (join from1826 from1858)) (join (join from1890 from1922) (join from1954 from1986))))))

end SquareSumCertificate

theorem OMA.solution : OMA.R_mse_2410720_R1.H1 := by
  intro m hlo hhi
  exact SquareSumCertificate.covered m hlo (by omega)
