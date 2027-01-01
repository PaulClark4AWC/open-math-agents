import OMAStatements.S_oeis_a143935_c2

-- Reduction oeis-a143935-c2.R1 (OEIS A143935: the least exponent t such that every interval
-- [n^k, (n+1)^k], k ≥ t, n ≥ 1, contains a prime is t0 = log 127 / log 16).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps:
-- * the minimality half of `IsLeast`: no t < t0 works. For such t take k = max t (873/500) < t0.
--   Then 113 < 15^k (from 113^500 < 15^873) and 16^k < 16^t0 = 127, so [15^k, 16^k] lies inside
--   (113, 127), which has no prime.
-- * the existence half whenever 2 n^k ≤ (n+1)^k, for every k ≥ t0 (Bertrand's postulate with a
--   real lower end). This covers n = 1 and n = 2 for every k ≥ t0, and every n ≤ k / log 2 - 1.
-- What is left: the existence half where (n+1)^k < 2 n^k, split at the exponent 2:
--   H1 for t0 ≤ k < 2, H2 for k ≥ 2 (k = 2 is Legendre's conjecture).

namespace OMA.R_oeis_a143935_c2_R1

/-- Exponents from `log 127 / log 16` up to (not including) 2, in the range where Bertrand's
postulate does not already give a prime. -/
def H1 : Prop :=
  ∀ k : ℝ, Real.log 127 / Real.log 16 ≤ k → k < 2 → ∀ n : ℕ, 1 ≤ n →
    ((n + 1 : ℕ) : ℝ) ^ k < 2 * (n : ℝ) ^ k →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k

/-- Exponents `k ≥ 2` (Legendre's conjecture is the case `k = 2`), in the same range. -/
def H2 : Prop :=
  ∀ k : ℝ, 2 ≤ k → ∀ n : ℕ, 1 ≤ n →
    ((n + 1 : ℕ) : ℝ) ^ k < 2 * (n : ℝ) ^ k →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k

/-- Bertrand's postulate for a real lower end: every `x ≥ 1` has a prime in `[x, 2x]`. -/
theorem bertrand_real (x : ℝ) (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x := by
  have hN : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
    omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hN
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : ⌊x⌋₊ + 1 ≤ p := hlt
    have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h3 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  · have h1 : (p : ℝ) ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hle
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    push_cast at h1
    linarith

/-- `16 ^ (log 127 / log 16) = 127`. -/
theorem sixteen_rpow_t0 : (16 : ℝ) ^ (Real.log 127 / Real.log 16) = 127 := by
  have h16 : Real.log 16 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ h16,
    Real.exp_log (by norm_num)]

/-- `1746/1000 < log 127 / log 16`, from `16 ^ 873 < 127 ^ 500`. -/
theorem c_lt_t0 : (873 / 500 : ℝ) < Real.log 127 / Real.log 16 := by
  have hpow : ((16 : ℝ) ^ (873 / 500 : ℝ)) ^ (500 : ℕ) = (16 : ℝ) ^ (873 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : ((16 : ℝ) ^ (873 / 500 : ℝ)) ^ (500 : ℕ) < (127 : ℝ) ^ (500 : ℕ) := by
    rw [hpow]
    have h : (16 : ℕ) ^ 873 < 127 ^ 500 := by
      rw [show (873 : ℕ) = 9 * 97 from rfl, show (500 : ℕ) = 5 * 100 from rfl, pow_mul, pow_mul]
      norm_num
    exact_mod_cast h
  have h1 : (16 : ℝ) ^ (873 / 500 : ℝ) < 127 :=
    lt_of_pow_lt_pow_left₀ 500 (by norm_num) hlt
  rw [← sixteen_rpow_t0] at h1
  exact (Real.rpow_lt_rpow_left_iff (by norm_num)).mp h1

/-- `113 < 15 ^ (873/500)`, from `113 ^ 500 < 15 ^ 873`. -/
theorem fifteen_rpow_c : (113 : ℝ) < (15 : ℝ) ^ (873 / 500 : ℝ) := by
  have hpow : ((15 : ℝ) ^ (873 / 500 : ℝ)) ^ (500 : ℕ) = (15 : ℝ) ^ (873 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (113 : ℝ) ^ (500 : ℕ) < ((15 : ℝ) ^ (873 / 500 : ℝ)) ^ (500 : ℕ) := by
    rw [hpow]
    have h : (113 : ℕ) ^ 500 < 15 ^ 873 := by
      rw [show (873 : ℕ) = 9 * 97 from rfl, show (500 : ℕ) = 5 * 100 from rfl, pow_mul, pow_mul]
      norm_num
    exact_mod_cast h
  exact lt_of_pow_lt_pow_left₀ 500 (Real.rpow_nonneg (by norm_num) _) hlt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143935_c2.main := by
  intro h1 h2
  constructor
  · -- `log 127 / log 16` works: Bertrand where `(n+1)^k ≥ 2 n^k`, else H1 or H2.
    intro k hk n hn
    by_cases hb : 2 * (n : ℝ) ^ k ≤ ((n + 1 : ℕ) : ℝ) ^ k
    · have hk0 : 0 ≤ k := le_trans (div_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by norm_num))) hk
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      obtain ⟨p, hp, hl, hr⟩ := bertrand_real ((n : ℝ) ^ k) (Real.one_le_rpow hn1 hk0)
      exact ⟨p, hp, hl, hr.trans hb⟩
    · rw [not_le] at hb
      by_cases hk2 : k < 2
      · exact h1 k hk hk2 n hn hb
      · exact h2 k (not_lt.mp hk2) n hn hb
  · -- nothing smaller works: base 15 has no prime in `(113, 127)`.
    intro t ht
    by_contra hlt
    rw [not_le] at hlt
    set k := max t (873 / 500 : ℝ) with hkdef
    have hkt : t ≤ k := le_max_left _ _
    have hkc : (873 / 500 : ℝ) ≤ k := le_max_right _ _
    have hk0 : k < Real.log 127 / Real.log 16 := max_lt hlt c_lt_t0
    obtain ⟨p, hp, hl, hr⟩ := ht k hkt 15 (by norm_num)
    have hlow : (113 : ℝ) < p := by
      have : (15 : ℝ) ^ (873 / 500 : ℝ) ≤ (15 : ℝ) ^ k :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hkc
      have hl' : ((15 : ℕ) : ℝ) ^ k ≤ (p : ℝ) := hl
      push_cast at hl'
      linarith [fifteen_rpow_c]
    have hhigh : (p : ℝ) < 127 := by
      have : (16 : ℝ) ^ k < (16 : ℝ) ^ (Real.log 127 / Real.log 16) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk0
      rw [sixteen_rpow_t0] at this
      have hr' : (p : ℝ) ≤ ((15 + 1 : ℕ) : ℝ) ^ k := hr
      push_cast at hr'
      linarith
    have hp1 : 113 < p := by exact_mod_cast hlow
    have hp2 : p < 127 := by exact_mod_cast hhigh
    interval_cases p <;> norm_num at hp

end OMA.R_oeis_a143935_c2_R1
