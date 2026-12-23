import OMAReductions.R_oeis_a387760_R1_H2_R1

/-!
# oeis-a387760.R1.H2.R1.H1: the 192 covering classes

Each covering class (L, r) of the list in the reduction comes with a prime
divisor q (5 <= q <= 1422061) such that q divides 64 * 3^r - 1 or 64 * 3^r + 1,
and 3^L = 1 or 3^L = -1 modulo q. Hence for k = r (mod L), q divides one of
64 * 3^k - 1 and 64 * 3^k + 1; for k > 256 that number is larger than q, so the
two numbers are not both prime. All 192 certificates are checked by the kernel.
-/

namespace A387760Cover

private structure Rule where
  period : ℕ
  residue : ℕ
  divisor : ℕ
  plus : Bool

private def termAt (plus : Bool) (k : ℕ) : ℕ :=
  if plus then 64 * 3 ^ k + 1 else 64 * 3 ^ k - 1

private def rules : List Rule :=
  [
   ⟨2, 0, 5, true⟩, ⟨3, 0, 7, false⟩, ⟨5, 3, 11, false⟩, ⟨5, 4, 61, true⟩, ⟨8, 1, 193, true⟩, ⟨11, 2, 23, false⟩,
   ⟨11, 10, 67, false⟩, ⟨17, 5, 103, true⟩, ⟨17, 12, 307, false⟩, ⟨23, 13, 47, false⟩, ⟨25, 5, 151, true⟩, ⟨29, 8, 59, false⟩,
   ⟨39, 23, 6553, false⟩, ⟨41, 17, 83, false⟩, ⟨43, 26, 431, false⟩, ⟨51, 8, 613, true⟩, ⟨53, 9, 107, false⟩, ⟨55, 22, 1321, true⟩,
   ⟨61, 23, 367, true⟩, ⟨65, 27, 131, false⟩, ⟨71, 62, 853, true⟩, ⟨73, 59, 439, true⟩, ⟨83, 17, 499, true⟩, ⟨83, 31, 167, false⟩,
   ⟨83, 48, 997, true⟩, ⟨89, 84, 179, false⟩, ⟨93, 47, 1117, true⟩, ⟨95, 1, 191, false⟩, ⟨103, 37, 619, true⟩, ⟨107, 66, 643, false⟩,
   ⟨113, 49, 227, false⟩, ⟨119, 104, 239, false⟩, ⟨121, 85, 727, true⟩, ⟨121, 107, 2179, true⟩, ⟨125, 115, 251, false⟩, ⟨129, 32, 1549, true⟩,
   ⟨131, 82, 263, false⟩, ⟨131, 113, 787, true⟩, ⟨139, 101, 1669, true⟩, ⟨147, 64, 3529, false⟩, ⟨155, 37, 311, false⟩, ⟨161, 102, 1933, true⟩,
   ⟨161, 123, 967, true⟩, ⟨165, 67, 991, true⟩, ⟨169, 148, 2029, true⟩, ⟨169, 150, 4057, false⟩, ⟨173, 25, 347, false⟩, ⟨179, 140, 359, false⟩,
   ⟨191, 110, 383, false⟩, ⟨193, 145, 6563, false⟩, ⟨199, 57, 2389, false⟩, ⟨207, 166, 4969, true⟩, ⟨209, 71, 419, false⟩, ⟨217, 88, 1303, false⟩,
   ⟨221, 25, 443, false⟩, ⟨233, 52, 1399, false⟩, ⟨233, 146, 467, false⟩, ⟨239, 38, 479, false⟩, ⟨241, 118, 4339, false⟩, ⟨247, 44, 8893, true⟩,
   ⟨251, 166, 503, false⟩, ⟨257, 201, 1543, true⟩, ⟨259, 175, 3109, false⟩, ⟨271, 239, 3253, true⟩, ⟨281, 88, 563, false⟩, ⟨281, 125, 3373, true⟩,
   ⟨293, 114, 587, false⟩, ⟨293, 188, 1759, false⟩, ⟨293, 252, 3517, true⟩, ⟨297, 248, 1783, false⟩, ⟨299, 61, 7177, false⟩, ⟨299, 246, 599, false⟩,
   ⟨307, 224, 7369, true⟩, ⟨311, 48, 14929, true⟩, ⟨311, 164, 3733, true⟩, ⟨311, 270, 1867, false⟩, ⟨313, 146, 1879, false⟩, ⟨321, 158, 3853, true⟩,
   ⟨323, 8, 647, false⟩, ⟨329, 191, 659, false⟩, ⟨337, 301, 8089, true⟩, ⟨341, 170, 4093, true⟩, ⟨359, 16, 719, false⟩, ⟨367, 173, 2203, true⟩,
   ⟨371, 290, 743, false⟩, ⟨389, 28, 51349, true⟩, ⟨395, 261, 5531, false⟩, ⟨397, 65, 2383, true⟩, ⟨413, 100, 827, false⟩, ⟨413, 264, 4957, true⟩,
   ⟨419, 11, 839, false⟩, ⟨423, 32, 5077, true⟩, ⟨431, 176, 863, false⟩, ⟨433, 133, 5197, false⟩, ⟨439, 186, 13171, false⟩, ⟨443, 53, 887, false⟩,
   ⟨445, 197, 2671, true⟩, ⟨455, 140, 8191, false⟩, ⟨455, 320, 911, false⟩, ⟨463, 176, 11113, false⟩, ⟨467, 28, 2803, false⟩, ⟨473, 66, 17029, true⟩,
   ⟨473, 148, 947, false⟩, ⟨485, 15, 971, false⟩, ⟨485, 206, 145501, true⟩, ⟨486, 7, 139969, true⟩, ⟨491, 76, 983, false⟩, ⟨497, 242, 23857, false⟩,
   ⟨503, 222, 12073, false⟩, ⟨503, 277, 3019, true⟩, ⟨503, 447, 36217, false⟩, ⟨509, 51, 1019, false⟩, ⟨511, 269, 3067, true⟩, ⟨551, 133, 1103, false⟩,
   ⟨553, 178, 6637, true⟩, ⟨553, 256, 3319, false⟩, ⟨557, 321, 3343, true⟩, ⟨559, 111, 6709, false⟩, ⟨563, 11, 13513, false⟩, ⟨569, 370, 10243, false⟩,
   ⟨575, 166, 1151, false⟩, ⟨581, 112, 1163, false⟩, ⟨583, 14, 3499, false⟩, ⟨593, 481, 1187, false⟩, ⟨594, 97, 28513, false⟩, ⟨601, 63, 3607, true⟩,
   ⟨601, 512, 7213, true⟩, ⟨623, 462, 3739, false⟩, ⟨631, 300, 7573, true⟩, ⟨639, 160, 7669, true⟩, ⟨641, 396, 1283, false⟩, ⟨641, 540, 3847, false⟩,
   ⟨643, 206, 7717, true⟩, ⟨651, 224, 140617, true⟩, ⟨651, 542, 3907, false⟩, ⟨653, 225, 1307, false⟩, ⟨655, 175, 39301, false⟩, ⟨659, 476, 1319, false⟩,
   ⟨661, 622, 3967, false⟩, ⟨671, 160, 8053, true⟩, ⟨671, 634, 68443, false⟩, ⟨683, 341, 4099, true⟩, ⟨683, 345, 1367, false⟩, ⟨685, 76, 1422061, true⟩,
   ⟨685, 287, 119191, true⟩, ⟨685, 661, 8221, false⟩, ⟨705, 205, 8461, false⟩, ⟨713, 495, 1427, false⟩, ⟨719, 249, 1439, false⟩, ⟨719, 661, 17257, true⟩,
   ⟨723, 76, 8677, true⟩, ⟨725, 127, 1451, false⟩, ⟨729, 14, 17497, false⟩, ⟨738, 479, 17713, true⟩, ⟨743, 211, 1487, false⟩, ⟨747, 532, 4483, false⟩,
   ⟨749, 253, 1499, false⟩, ⟨752, 355, 18049, true⟩, ⟨761, 184, 82189, true⟩, ⟨761, 270, 1523, false⟩, ⟨763, 196, 9157, true⟩, ⟨767, 476, 23011, false⟩,
   ⟨773, 599, 9277, true⟩, ⟨775, 435, 37201, true⟩, ⟨785, 86, 1571, false⟩, ⟨801, 520, 9613, true⟩, ⟨803, 349, 19273, false⟩, ⟨815, 586, 11411, false⟩,
   ⟨825, 767, 9901, true⟩, ⟨833, 446, 1667, false⟩, ⟨835, 572, 5011, false⟩, ⟨843, 331, 20233, false⟩, ⟨843, 820, 5059, false⟩, ⟨867, 358, 20809, false⟩,
   ⟨869, 677, 10429, false⟩, ⟨873, 283, 10477, true⟩, ⟨905, 120, 1811, false⟩, ⟨913, 705, 10957, true⟩, ⟨915, 596, 21961, false⟩, ⟨921, 562, 5527, false⟩,
   ⟨933, 647, 11197, false⟩, ⟨965, 236, 1931, false⟩, ⟨985, 947, 11821, false⟩, ⟨1045, 402, 6271, false⟩, ⟨1105, 1082, 79561, true⟩, ⟨1118, 773, 26833, true⟩,
   ⟨1175, 725, 2351, false⟩, ⟨1235, 87, 59281, false⟩, ⟨1265, 927, 2531, false⟩, ⟨1375, 366, 13751, false⟩, ⟨1705, 671, 102301, true⟩, ⟨1815, 587, 10891, true⟩]

private def classes : List (ℕ × ℕ) := rules.map fun c => (c.period, c.residue)

private def Valid (rule : Rule) : Prop :=
  1 < rule.divisor ∧ rule.divisor < 64 * 3 ^ 257 - 1 ∧
    (3 ^ rule.period ≡ 1 [MOD rule.divisor] ∨ 3 ^ rule.period + 1 ≡ 0 [MOD rule.divisor]) ∧
    rule.divisor ∣ termAt rule.plus rule.residue

private instance (rule : Rule) : Decidable (Valid rule) := by
  unfold Valid
  infer_instance

private theorem validity (rule : Rule) (hm : rule ∈ rules) : Valid rule := by
  have hc : rules.all (fun r => decide (Valid r)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hm)

private theorem no_twins_of_hit {k : ℕ} (hk : 257 ≤ k) {rule : Rule}
    (hv : Valid rule) (he : k % rule.period = rule.residue) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  obtain ⟨hd1, hd2, hper, hdvd⟩ := hv
  set d := rule.divisor
  set L := rule.period
  set r := rule.residue
  have hkde : L * (k / L) + r = k := by rw [← he]; exact Nat.div_add_mod k L
  have hpow : 3 ^ k = (3 ^ L) ^ (k / L) * 3 ^ r := by
    rw [← pow_mul, ← pow_add, hkde]
  -- q := (3^L) ^ (k / L) is ≡ 1 or ≡ -1 modulo d
  have hq : (3 ^ L) ^ (k / L) ≡ 1 [MOD d] ∨ ((3 ^ L) ^ (k / L) + 1) ≡ 0 [MOD d] := by
    rcases hper with h1 | hm1
    · left
      simpa using h1.pow (k / L)
    · have hdvd1 : (d : ℤ) ∣ ((3 ^ L : ℕ) : ℤ) + 1 := by
        have h := Nat.modEq_zero_iff_dvd.mp hm1
        have h' : (d : ℤ) ∣ ((3 ^ L + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
        push_cast at h'
        exact h'
      have hint : ((3 ^ L : ℕ) : ℤ) ≡ -1 [ZMOD d] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨c, hc⟩ := hdvd1
        exact ⟨-c, by linarith⟩
      have hp := hint.pow (k / L)
      rw [Nat.cast_pow] at hp
      rcases Nat.even_or_odd (k / L) with hev | hod
      · left
        have hpe : ((-1 : ℤ)) ^ (k / L) = 1 := hev.neg_one_pow
        rw [hpe] at hp
        have hp' : ((((3 ^ L) ^ (k / L) : ℕ)) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD d] := by
          simpa using hp
        exact Int.natCast_modEq_iff.mp hp'
      · right
        have hpo : ((-1 : ℤ)) ^ (k / L) = -1 := hod.neg_one_pow
        rw [hpo] at hp
        apply Nat.modEq_zero_iff_dvd.mpr
        have hd : (d : ℤ) ∣ (-1 - ((((3 ^ L) ^ (k / L) : ℕ)) : ℤ)) := (Int.modEq_iff_dvd).mp hp
        have hd2 : (d : ℤ) ∣ ((((3 ^ L) ^ (k / L) + 1 : ℕ)) : ℤ) := by
          obtain ⟨c, hc⟩ := hd
          exact ⟨-c, by push_cast at hc ⊢; linarith⟩
        exact Int.natCast_dvd_natCast.mp hd2
  have hbig : 64 * 3 ^ 257 - 1 ≤ 64 * 3 ^ k - 1 := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 3) hk
    omega
  -- conclude: d divides one of the two terms at k
  have key : d ∣ 64 * 3 ^ k - 1 ∨ d ∣ 64 * 3 ^ k + 1 := by
    have hA : 1 ≤ 64 * 3 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hAr : 1 ≤ 64 * 3 ^ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rcases hq with hq1 | hqm
    · -- 3^k ≡ 3^r
      have hc : 3 ^ k ≡ 3 ^ r [MOD d] := by
        rw [hpow]
        simpa using hq1.mul_right (3 ^ r)
      have hm := hc.mul_left 64
      cases hs : rule.plus
      · left
        have hdvd' : d ∣ 64 * 3 ^ r - 1 := by simpa [termAt, hs] using hdvd
        have hcong : 64 * 3 ^ k - 1 ≡ 64 * 3 ^ r - 1 [MOD d] := hm.sub hA hAr (Nat.ModEq.refl 1)
        exact (hcong.dvd_iff dvd_rfl).mpr hdvd'
      · right
        have hdvd' : d ∣ 64 * 3 ^ r + 1 := by simpa [termAt, hs] using hdvd
        have hcong : 64 * 3 ^ k + 1 ≡ 64 * 3 ^ r + 1 [MOD d] := hm.add_right 1
        exact (hcong.dvd_iff dvd_rfl).mpr hdvd'
    · -- 3^k ≡ -3^r : 64*3^k + 64*3^r ≡ 0
      have hsum : 3 ^ k + 3 ^ r ≡ 0 [MOD d] := by
        rw [hpow]
        have := hqm.mul_right (3 ^ r)
        simpa [add_mul] using this
      have hm := hsum.mul_left 64
      have hm' : 64 * 3 ^ k + 64 * 3 ^ r ≡ 0 [MOD d] := by simpa [mul_add] using hm
      have hds : d ∣ 64 * 3 ^ k + 64 * 3 ^ r := Nat.modEq_zero_iff_dvd.mp hm'
      cases hs : rule.plus
      · -- d ∣ 64*3^r - 1, so d ∣ 64*3^k + 1
        right
        have hdvd' : d ∣ 64 * 3 ^ r - 1 := by simpa [termAt, hs] using hdvd
        have e : (64 * 3 ^ k + 64 * 3 ^ r) = (64 * 3 ^ k + 1) + (64 * 3 ^ r - 1) := by omega
        rw [e] at hds
        exact (Nat.dvd_add_iff_left hdvd').mpr hds
      · left
        have hdvd' : d ∣ 64 * 3 ^ r + 1 := by simpa [termAt, hs] using hdvd
        have e : (64 * 3 ^ k + 64 * 3 ^ r) = (64 * 3 ^ k - 1) + (64 * 3 ^ r + 1) := by omega
        rw [e] at hds
        exact (Nat.dvd_add_iff_left hdvd').mpr hds
  have hdk : d < 64 * 3 ^ k - 1 := by omega
  intro h
  rcases key with hdiv | hdiv
  · rcases (Nat.dvd_prime h.1).mp hdiv with h' | h' <;> omega
  · have hle : 64 * 3 ^ k - 1 ≤ 64 * 3 ^ k + 1 := by omega
    rcases (Nat.dvd_prime h.2).mp hdiv with h' | h' <;> omega

theorem cover : OMA.R_oeis_a387760_R1_H2_R1.H1 := by
  intro k hk hcov
  obtain ⟨c, hc, hkc⟩ := hcov
  have hsub : ∀ c ∈ ([
  (2,0),(3,0),(5,3),(5,4),(8,1),(11,2),(11,10),(17,5),(17,12),(23,13),(25,5),(29,8),(39,23),(41,17),
  (43,26),(51,8),(53,9),(55,22),(61,23),(65,27),(71,62),(73,59),(83,17),(83,31),(83,48),(89,84),
  (93,47),(95,1),(103,37),(107,66),(113,49),(119,104),(121,85),(121,107),(125,115),(129,32),
  (131,82),(131,113),(139,101),(147,64),(155,37),(161,102),(161,123),(165,67),(169,148),(169,150),
  (173,25),(179,140),(191,110),(193,145),(199,57),(207,166),(209,71),(217,88),(221,25),(233,52),
  (233,146),(239,38),(241,118),(247,44),(251,166),(257,201),(259,175),(271,239),(281,88),(281,125),
  (293,114),(293,188),(293,252),(297,248),(299,61),(299,246),(307,224),(311,48),(311,164),(311,270),
  (313,146),(321,158),(323,8),(329,191),(337,301),(341,170),(359,16),(367,173),(371,290),(389,28),
  (395,261),(397,65),(413,100),(413,264),(419,11),(423,32),(431,176),(433,133),(439,186),(443,53),
  (445,197),(455,140),(455,320),(463,176),(467,28),(473,66),(473,148),(485,15),(485,206),(486,7),
  (491,76),(497,242),(503,222),(503,277),(503,447),(509,51),(511,269),(551,133),(553,178),(553,256),
  (557,321),(559,111),(563,11),(569,370),(575,166),(581,112),(583,14),(593,481),(594,97),(601,63),
  (601,512),(623,462),(631,300),(639,160),(641,396),(641,540),(643,206),(651,224),(651,542),
  (653,225),(655,175),(659,476),(661,622),(671,160),(671,634),(683,341),(683,345),(685,76),
  (685,287),(685,661),(705,205),(713,495),(719,249),(719,661),(723,76),(725,127),(729,14),(738,479),
  (743,211),(747,532),(749,253),(752,355),(761,184),(761,270),(763,196),(767,476),(773,599),
  (775,435),(785,86),(801,520),(803,349),(815,586),(825,767),(833,446),(835,572),(843,331),
  (843,820),(867,358),(869,677),(873,283),(905,120),(913,705),(915,596),(921,562),(933,647),
  (965,236),(985,947),(1045,402),(1105,1082),(1118,773),(1175,725),(1235,87),(1265,927),(1375,366),
  (1705,671),(1815,587)] : List (ℕ × ℕ)), c ∈ classes := by
    decide +kernel
  obtain ⟨rule, hrule, hrc⟩ := List.mem_map.mp (hsub c hc)
  apply no_twins_of_hit (by omega) (validity rule hrule)
  have e1 : rule.period = c.1 := congrArg Prod.fst hrc
  have e2 : rule.residue = c.2 := congrArg Prod.snd hrc
  rw [e1, e2]
  exact hkc

end A387760Cover

theorem OMA.solution : OMA.R_oeis_a387760_R1_H2_R1.H1 := A387760Cover.cover
